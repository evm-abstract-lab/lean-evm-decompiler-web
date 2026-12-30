import {describeTerm, languageVersion} from "./lang-semantics.js";

// The canonical codec keeps operators, layout arguments and qualified names
// intact within a text node. The codec prints ascii"..." and hex"..." without
// escapes. Consume each quoted payload as one opaque match, including spaces,
// identifiers, operators and punctuation that would otherwise be terms.
// These offsets belong only to DOM text. They never enter the source map.
const lexeme = /"[^"\n]*"|0x[\da-f]+|\d+|evm-lang|x\d+\.\.x\d+|uint256\*[1-9]\d*|@?[a-zA-Z_]\w*(?:\.\w+)*(?:<\w+(?:, \w+)*>)?|\.\.<|==|!=|<<|>>|<=|>=|\+\+|\|\||&&|->|[!+*/%&|^<>=-]/g;
const $ = id => document.getElementById(id);

function caretAt(x, y) {
  const caret = document.caretPositionFromPoint?.(x, y);
  if (caret) return {node: caret.offsetNode, offset: caret.offset};
  const range = document.caretRangeFromPoint?.(x, y);
  if (range) return {node: range.startContainer, offset: range.startOffset};
}

// Account for both axes without scrolling the document or resetting a
// deliberate horizontal pan when the requested text is already visible.
export function revealText(code, rect, center = false) {
  if (!rect) return;
  const pane = code.getBoundingClientRect();
  if (center || rect.top < pane.top || rect.bottom > pane.top + code.clientHeight)
    code.scrollTop += rect.top - pane.top - code.clientHeight / 3;
  const left = rect.left - pane.left, right = rect.right - pane.left;
  if (rect.width > code.clientWidth - 16 && !center && right > 0 && left < code.clientWidth) return;
  if (left < 0 || right > code.clientWidth)
    code.scrollLeft += Math.min(left - 8, Math.max(0, right - code.clientWidth + 8));
}

// Positions here are DOM UTF-16 offsets, never certificate byte offsets.
function textOffset(code, range) {
  const prefix = new Range();
  prefix.selectNodeContents(code);
  prefix.setEnd(range.startContainer, range.startOffset);
  return prefix.toString().length;
}

// Resolve one name in the displayed projection on demand. A binder takes
// effect only after the semicolon ending its initializer. Nested arms can
// reuse the same number, even in the right-hand side of a new binding.
function localBinding(code, hit, excerpt) {
  const name = hit.range.toString();
  if (!/^x(?:0|[1-9]\d*)$/.test(name)) return;
  const text = code.textContent;
  const at = textOffset(code, hit.range);
  const info = bindingAt(text, name, at);
  if (info) return {...info, origin: hit.range};
  // A section may start inside a larger binding. Resolve in the same
  // projection and only highlight references in the displayed interval.
  // Re-rendering invalidates DOM Ranges, so keep the original text offset.
  if (!excerpt) return;
  const {start, lines} = excerpt.lines ??= sectionLines(excerpt, text);
  const row = lines.find(r => r.local <= at && at < r.local + r.size);
  if (!row) return;
  const whole = bindingAt(excerpt.source, name, row.full + at - row.local, true);
  if (!whole || whole.start >= start) return;
  const refs = [];
  let i = 0;
  for (const [lo, hi] of whole.refs ?? []) {
    if (lo < start) continue;
    while (i < lines.length && lines[i].full + lines[i].size <= lo) i++;
    const line = lines[i];
    if (!line) break;
    if (lo >= line.full && hi <= line.full + line.size)
      refs.push([line.local + lo - line.full, line.local + hi - line.full]);
  }
  return {...whole, refs, external: {whole, from:at, to:at + name.length, expand:excerpt.expand}};
}

// Section rendering strips a common margin. Match each line against
// its original spelling, allowing only the removed leading spaces.
function sectionLines(excerpt, text) {
  const {start, raw} = excerpt.interval();
  const lines = [];
  let local = 0, full = start;
  for (const line of raw.split("\n")) {
    const end = text.indexOf("\n", local);
    const size = (end < 0 ? text.length : end) - local;
    const removed = line.length - size;
    if (removed < 0 || !/^ *$/.test(line.slice(0, removed)) ||
        line.slice(removed) !== text.slice(local, local + size)) return {lines:[]};
    lines.push({local, full:full + removed, size});
    local += size + 1;
    full += line.length + 1;
  }
  return {start, lines};
}

// Locate the same UTF-16 character in the untrimmed source. Clipped
// entries may start in a binding and omit indentation from every line.
function termPosition(code, range, excerpt) {
  const offset = textOffset(code, range), text = code.textContent;
  let source = text, at = offset;
  if (excerpt) {
    const {lines} = excerpt.lines ??= sectionLines(excerpt, text);
    const row = lines.find(r => r.local <= offset && offset < r.local + r.size);
    if (!row) return;
    source = excerpt.source;
    at = row.full + offset - row.local;
  }
  return {source, at, offset, text};
}

function callArguments(code, range, excerpt, resolve) {
  if (!resolve) return;
  const name = range.toString();
  const position = termPosition(code, range, excerpt);
  if (!position) return;
  const {source, at, offset, text} = position;
  const call = resolve(name, source, at);
  if (!call || !text.startsWith(call.raw, offset)) return;
  const links = [], seen = new Set();
  for (const match of call.raw.slice(call.first).matchAll(/\bx(?:0|[1-9]\d*)\b/g)) {
    if (seen.has(match[0])) continue;
    const start = offset + call.first + match.index;
    links.push({name:match[0], start, end:start + match[0].length});
    seen.add(match[0]);
  }
  return {...call, links};
}

// Read the arguments in the displayed projection. A cast, tuple, layout
// or quoted literal may itself contain commas. Fall back to the dictionary
// when the complete call cannot be paired with its declared fields.
function storeArguments(code, range) {
  const token = range.toString();
  const layout = /^abi\.packed_store<(\w+(?:, \w+)*)>$/.exec(token);
  if (!layout) return;
  const fields = layout[1].split(", ");
  const start = textOffset(code, range) + token.length;
  const body = code.textContent.slice(start, start + 2048);
  if (body[0] !== "(") return;
  let depth = 0, at = 1;
  const args = [], links = [], seen = new Set();
  const parts = /"[^"\n]*"|[a-zA-Z_]\w*(?:\.\w+)*<\w+(?:, \w+)*>|\bx(?:0|[1-9]\d*)\b|[(),";{}\n]/g;
  parts.lastIndex = 1;
  for (const match of body.matchAll(parts)) {
    const part = match[0];
    if (part === "(") { depth++; continue; }
    if (part === ")" && depth) { depth--; continue; }
    if (part === "," && depth) continue;
    if (part === "," || part === ")") {
      const value = body.slice(at, match.index);
      if (!value || value !== value.trim()) return;
      args.push(value);
      if (part === ")") {
        if (args.length !== 1 + fields.length * 2) return;
        const rows = fields.map((field, i) =>
          i + " · " + field + " · 偏移 " + args[2*i + 1] + " ← " + args[2*i + 2]);
        return {bindings:["原缓冲区 " + args[0], ...rows].join("\n"), links};
      }
      if (body[match.index + 1] !== " ") return;
      at = match.index + 2;
    } else if (part.length === 1) {
      return;
    } else if (/^x\d+$/.test(part) && !seen.has(part)) {
      seen.add(part);
      const pos = start + match.index;
      links.push({name:part, start:pos, end:pos + part.length});
    }
  }
}

// Offer the references on the initializer's first line. This is a
// lexical link, including price operands in the metered view. Never
// claim an enclosing tuple depends on every name used by its producer.
function initializerLinks(line, offset) {
  const links = [], seen = new Set();
  const at = line.indexOf(" = ");
  if (at < 0) return links;
  const rhs = line.slice(at + 3);
  for (const hit of rhs.matchAll(/"[^"\n]*"|[{};]|\bx\d+(?:\.\.x\d+)?\b/g)) {
    const name = hit[0];
    if (name.startsWith('"')) continue;
    if (!name.startsWith("x")) break;
    if (!/^x(?:0|[1-9]\d*)$/.test(name) || seen.has(name)) continue;
    seen.add(name);
    const start = offset + at + 3 + hit.index;
    links.push({name, start, end:start + name.length});
    if (links.length === 6) break;
  }
  return links;
}

function bindingAt(text, name, at, external = false) {
  const value = Number(name.slice(1));
  if (!Number.isSafeInteger(value) || text.slice(at, at + name.length) !== name) return;
  if (/\w/.test(text[at - 1] ?? "") || /\w/.test(text[at + name.length] ?? "")) return;
  const tokens = /"[^"\n]*"|[{};]|(\blet|\bmut|@inline) (x\d+|_|\([^()\n]*\)) = |\bx(\d+)(?:\.\.x(\d+))?\b|^fn f\d+\(([^()\n]*)\)[^{}\n]*\{|\b(?:fn|for|build_bytes)\b/gm;
  const stack = [];
  let binding, pending, selected;
  for (const match of text.matchAll(tokens)) {
    if (match.index > at && !selected) return;
    const [token, kind, names, id, endId, args] = match;
    if (token[0] === '"') {
      if (match.index <= at && match.index + token.length > at) return;
    } else if (args !== undefined) {
      stack.push({binding, pending});
      binding = pending = undefined;
      const base = match.index + token.indexOf("(") + 1;
      for (const arg of args.matchAll(/\bx(\d+): /g)) {
        if (Number(arg[1]) !== value) continue;
        const start = base + arg.index;
        binding = {kind:"parameter", start, end:start + name.length, lineStart:match.index, refs: []};
        if (at >= start && at < binding.end) selected = binding;
      }
    } else if (token === "{") {
      stack.push({binding, pending});
      pending = undefined;
    } else if (token === "}") {
      if (!stack.length) return;
      ({binding, pending} = stack.pop());
    } else if (token === ";") {
      binding = pending ?? binding;
      pending = undefined;
    } else if (kind) {
      if (!names.includes(name) && !names.includes("..")) continue;
      let position = 0;
      for (const part of names.matchAll(/x(\d+)(?:\.\.x(\d+))?|_/g)) {
        position++;
        if (part[0] === "_") continue;
        const first = Number(part[1]), last = Number(part[2] ?? part[1]);
        if (!Number.isSafeInteger(first) || !Number.isSafeInteger(last) || first > last) return;
        if (value < first || value > last) {
          position += last - first;
          continue;
        }
        const start = match.index + kind.length + 1 + part.index;
        const end = start + part[0].length;
        pending = {kind, start, end, lineStart: match.index, refs: [],
          position: names.startsWith("(") ? position + value - first : 0};
        if (at >= start && at < end) selected = pending;
        break;
      }
    } else if (id !== undefined) {
      // Only the declaration in scope here owns the reference. A printed
      // range is one token, including when used by a sequence of moves.
      if (!binding || value < Number(id) || value > Number(endId ?? id)) continue;
      const end = match.index + token.length;
      binding.refs.push([match.index, end]);
      if (match.index <= at && at < end) selected = binding;
    } else {
      // Builders and range indices have their own
      // scoping rules. Do not infer a link across an unsupported binder.
      if (!selected) return;
      selected.refs = null;
      break;
    }
  }
  if (!selected) return;
  const {kind, start, end, lineStart, position, refs} = selected;
  const mutable = kind === "mut";
  let line = 1;
  for (let i = text.indexOf("\n"); i >= 0 && i < lineStart; i = text.indexOf("\n", i + 1)) line++;
  const first = text.indexOf("\n", lineStart);
  const row = text.slice(lineStart, first < 0 ? undefined : first);
  const shortened = row.length > 200 ? row.slice(0, 91) + " … " + row.slice(-100) :
    row.endsWith("{") ? row + " …" : row;
  const entry = {
    ...describeTerm(name),
    signature: name + (external ? " · 全文第 " : " · 第 ") + line + " 行",
    summary: (kind === "parameter" ? "纯函数的参数" :
      mutable ? "可变局部变量" : kind === "@inline" ? "内联的局部变量" : "局部变量") +
      (position ? "，取这一组的第 " + position + " 个结果。" : "。") +
      (refs?.length ? (external ? "全文中有 " : "本视图中另有 ") + refs.length + " 处使用此变量。" : ""),
    rule: kind === "parameter" ? "由调用点显式传入。其他函数内的同名变量属于独立作用域。" :
      mutable ? "这里显示初始绑定。循环中的赋值可能已改变当前值。" :
      kind === "@inline" ? "按声明处的顺序求值，折叠资源后显示在使用处。" :
      "这里显示声明。其他分支可以重复使用同一个编号。",
    example: shortened
  };
  const links = kind === "parameter" ? [] : initializerLinks(row, lineStart);
  return {entry, start, end, line, refs, links, atDefinition: at >= start && at < end};
}

// Walk the existing text nodes once. Adding ranges never changes the
// rendered bytes, physical source links, selection or scroll position.
export function* rangesAt(code, spans) {
  const walker = document.createTreeWalker(code, NodeFilter.SHOW_TEXT);
  let node = walker.nextNode(), offset = 0;
  function seek(at) {
    while (node && offset + node.length <= at) {
      offset += node.length;
      node = walker.nextNode();
    }
    return node;
  }
  for (const [start, end] of spans) {
    if (!seek(start)) return;
    const range = new Range();
    range.setStart(node, start - offset);
    if (!seek(end - 1)) return;
    range.setEnd(node, end - offset);
    yield range;
  }
}

function termAt(node, match) {
  if (match[0].startsWith('"')) return null;
  const entry = describeTerm(match[0]);
  if (!entry) return null;
  const range = new Range();
  range.setStart(node, match.index);
  range.setEnd(node, match.index + match[0].length);
  return {range, entry};
}

export function createTermHelp(code) {
  const button = $("term-help"), card = $("term-card");
  const jump = $("term-jump"), inputs = $("term-inputs");
  const prev = $("term-prev"), next = $("term-next");
  let active = null, returnFocus = null, timer, excerpt, resolveCall, resolveGuard;
  button.title = $("term-tip").textContent;

  function atPoint(x, y) {
    if (button.hidden) return;
    const caret = caretAt(x, y);
    if (!caret || !code.contains(caret.node) || caret.node.nodeType !== Node.TEXT_NODE) return;
    for (const match of caret.node.data.matchAll(lexeme)) {
      if (match.index > caret.offset) break;
      if (match.index + match[0].length < caret.offset) continue;
      const hit = termAt(caret.node, match);
      if (!hit) continue;
      // The nearest caret may belong to a neighbouring word or a blank
      // margin. Test each fragment separately for wrapped layout names.
      const rects = hit.range.getClientRects();
      for (let fragment = 0; fragment < rects.length; fragment++) {
        const rect = rects[fragment];
        if (x >= rect.left && x < rect.right && y >= rect.top && y < rect.bottom)
          return {...hit, fragment};
      }
    }
  }

  // Walk only to the next known term, including unmapped syntax and nested
  // expressions. Never build a second tree or a document-wide token index.
  function adjacent(node, offset, backwards = false) {
    const walker = document.createTreeWalker(code, NodeFilter.SHOW_TEXT);
    walker.currentNode = node;
    do {
      let last = null;
      if (node.nodeType === Node.TEXT_NODE) {
        for (const match of node.data.matchAll(lexeme)) {
          if (backwards && match.index >= offset) break;
          if (!backwards && match.index < offset) continue;
          const hit = termAt(node, match);
          if (!hit) continue;
          if (!backwards) return hit;
          last = hit;
        }
      }
      if (last) return last;
      node = backwards ? walker.previousNode() : walker.nextNode();
      offset = backwards ? Infinity : 0;
    } while (node);
  }

  function close() {
    clearTimeout(timer);
    if (!active) return;
    card.hidden = true;
    inputs.replaceChildren();
    CSS.highlights?.delete("lang-term");
    CSS.highlights?.delete("lang-refs");
    active = returnFocus = null;
  }

  function dismiss() {
    const focus = returnFocus;
    close();
    focus?.focus({preventScroll: true});
  }

  // Resolve one selected operand only when requested. Keep the DOM
  // ranges within this rendering, and bound the trail independently
  // of the size or depth of the program.
  function trace(hit) {
    inputs.replaceChildren();
    const links = hit.local?.external ? [] : hit.call?.links ?? hit.store?.links ?? hit.local?.links ?? [];
    if (hit.guard) {
      inputs.hidden = false;
      for (const {label, visit} of hit.guard.targets) {
        control(label, label, () => { close(); visit(); });
      }
      return;
    }
    inputs.hidden = !hit.parent && !links.length;
    if (inputs.hidden) return;
    function control(text, label, run) {
      const item = document.createElement("button");
      item.type = "button";
      item.textContent = text;
      item.title = label;
      item.setAttribute("aria-label", label);
      item.onclick = run;
      inputs.append(item);
    }
    if (hit.parent) {
      const name = hit.parent.range.toString();
      control("← " + name, "回到上一层 " + name, () => browse(hit.parent));
    }
    if (!links.length) return;
    const label = document.createElement("span");
    label.textContent = hit.call ? "调用方变量" : hit.store ? "写入参数" : "声明首行引用";
    inputs.append(label);
    for (const {name, start, end} of links) {
      control(name, "跟踪引用 " + name, () => {
        const range = rangesAt(code, [[start, end]]).next().value;
        if (!range || range.toString() !== name) return close();
        const local = localBinding(code, {range}, excerpt);
        // Scope lookup may stop at an unsupported binder. The reference
        // itself is still a valid location with a generic language entry.
        const depth = (hit.depth ?? 0) + 1;
        const parent = depth > 16 ? {...hit, parent:null, depth:0} : hit;
        const entry = local?.entry ?? describeTerm(name);
        if (entry) browse({range, local, entry, parent, depth:(parent.depth ?? 0) + 1});
      });
    }
  }

  function show(hit) {
    clearTimeout(timer);
    if (!hit.local && /^x\d+$/.test(hit.entry.signature)) {
      const local = localBinding(code, hit, excerpt);
      if (local) hit = {...hit, local, entry: local.entry};
    }
    const {entry, range} = hit;
    // A tap may also have scrolled the original occurrence into view.
    const rect = range.getClientRects()[hit.fragment ?? 0];
    if (!rect) return;
    const fn = /^f\d+(?=\()/.exec(entry.signature)?.[0];
    if (fn && !hit.call) hit = {...hit, call:callArguments(code, range, excerpt, resolveCall)};
    if (!hit.store && entry.signature.startsWith("abi.packed_store<"))
      hit = {...hit, store:storeArguments(code, range)};
    if (resolveGuard && /^(?:if|&&|\|\||revert|invalid)$/.test(range.toString())) {
      const position = termPosition(code, range, excerpt);
      if (position) hit = {...hit, guard:resolveGuard(position.source, position.at)};
    }
    active = hit;
    // Each actual field is named again in the ordered list. Leave room
    // for the source buttons even on a narrow screen with full-width words.
    const signature = $("term-signature");
    signature.textContent = hit.store ? "abi.packed_store(…) → bytes" : entry.signature;
    signature.title = hit.store ? entry.signature : "";
    const role = fn && $("section-" + fn)?.dataset.summary;
    $("term-summary").textContent = hit.guard?.summary ?? (hit.store ?
      "每项写入完整的 32 字节大端字，后写覆盖先写。类型只标注字段前缀宽度。" :
      role ? "语法线索 · " + role : entry.summary);
    $("term-rule").hidden = !!hit.store;
    $("term-rule").textContent = hit.guard?.rule ?? hit.call?.offset ?? entry.rule;
    $("term-example").textContent = hit.guard?.example ?? hit.call?.bindings ?? hit.store?.bindings ?? entry.example;
    trace(hit);
    jump.hidden = !hit.openCall && (!hit.local || hit.local.atDefinition);
    jump.textContent = hit.openCall ? "查看函数定义" : hit.returning ? "回到引用" :
      hit.local?.external ? "查看全文声明" : "查看声明";
    $("term-sample-label").textContent = hit.guard ? "当前检查" : hit.local ? "声明" : hit.store ? "本次写入顺序" : hit.call ?
      "形参 ← 本次实参" + (hit.call.paid ? " · 省略前置计费" : "") : "示例";
    const source = $("term-source");
    source.textContent = "Lean 定义 · " + entry.path.split("/").at(-1) + ":" + entry.line + " ↗";
    source.href = "https://github.com/evm-abstract-lab/lean-evm-lang/blob/" +
      languageVersion + "/" + entry.path + "#L" + entry.line;
    if (CSS.highlights) {
      CSS.highlights.delete("lang-refs");
      if (hit.local?.refs) {
        const {start, end, refs} = hit.local;
        const related = new Highlight();
        const spans = hit.local.external ? refs : [[start, end], ...refs];
        for (const span of rangesAt(code, spans)) related.add(span);
        CSS.highlights.set("lang-refs", related);
      }
      const term = new Highlight(range);
      term.priority = 1;
      CSS.highlights.set("lang-term", term);
    }
    prev.disabled = !adjacent(range.startContainer, range.startOffset, true);
    next.disabled = !adjacent(range.endContainer, range.endOffset);
    const above = rect.top - 20, below = innerHeight - rect.bottom - 20;
    card.style.maxHeight = Math.min(innerHeight - 24, Math.max(above, below)) + "px";
    card.hidden = false;
    card.scrollTop = 0;
    const left = Math.min(rect.left, document.documentElement.clientWidth - card.offsetWidth - 12);
    card.style.left = Math.max(12, left) + "px";
    const top = below >= card.offsetHeight || below >= above ?
      rect.bottom + 8 : rect.top - card.offsetHeight - 8;
    card.style.top = Math.max(12, Math.min(top, innerHeight - card.offsetHeight - 12)) + "px";
    active.scroll = code.scrollTop;
    active.left = code.scrollLeft;
    active.page = scrollY;
  }

  function browse(hit) {
    if (!hit) return;
    if (!returnFocus) returnFocus = card.contains(document.activeElement) ? code : document.activeElement;
    const rect = hit.range.getClientRects()[0];
    revealText(code, rect);
    const moved = hit.range.getClientRects()[0];
    if (moved.top < 0 || moved.bottom > innerHeight) code.scrollIntoView({block: "nearest"});
    show(hit);
    card.focus({preventScroll: true});
  }

  function start() {
    if (button.hidden) return;
    if (active) return browse(active);
    const selection = window.getSelection();
    if (selection?.rangeCount && !selection.isCollapsed) {
      const range = selection.getRangeAt(0);
      // Check the lexer boundary as well as the selection. A literal can
      // contain the very same two characters as a short-circuit operator.
      const node = range.startContainer;
      const selected = range.toString();
      const variable = /^x\d+$/.test(selected) && code.contains(range.commonAncestorContainer);
      if (variable) {
        const local = localBinding(code, {range}, excerpt);
        if (local) return browse({range: range.cloneRange(), entry: local.entry, local});
      }
      if (node === range.endContainer && node.nodeType === Node.TEXT_NODE && code.contains(node) &&
          (variable || selected.startsWith("abi.packed_store<") ||
            /^(?:if|else|!|!=|==|<=|>=|<|>|\|\||&&|f\d+)$/.test(selected) ||
            resolveGuard && /^(?:revert|invalid)$/.test(selected))) {
        for (const match of node.data.matchAll(lexeme)) {
          if (match.index > range.startOffset) break;
          if (match.index === range.startOffset && match[0] === range.toString())
            return browse(termAt(node, match));
        }
        return;
      }
      if (variable) return;
    }
    const focus = document.activeElement;
    if (focus !== code && code.contains(focus)) {
      const first = adjacent(focus, 0);
      if (first && focus.contains(first.range.startContainer)) return browse(first);
      // A resource occurrence can consist only of digits inside @gas(...).
      if (focus.classList.contains("role-resource")) return browse(adjacent(focus, 0, true));
      return;
    }
    const pane = code.getBoundingClientRect();
    const caret = caretAt(pane.left + 16, Math.max(pane.top, 0) + 18);
    browse(caret && code.contains(caret.node) ? adjacent(caret.node, caret.offset) : adjacent(code, 0));
  }

  // Expanding an excerpt destroys its DOM ranges. Bookmark the bounded
  // operand trail in that excerpt, including the reference a declaration
  // can jump back to. Restore it only after returning to the same section.
  function mapTrail(hit, convert) {
    if (!hit) return;
    const range = convert(hit.range);
    if (!range) return;
    const local = hit.local && {...hit.local};
    if (local?.origin) {
      local.origin = local.origin === hit.range ? range : convert(local.origin);
      if (!local.origin) return;
    }
    return {...hit, range, local, parent:mapTrail(hit.parent, convert)};
  }

  jump.onclick = () => {
    const {local, returning, backTo, openCall} = active;
    if (openCall) {
      close();
      openCall();
      code.focus({preventScroll:true});
      return;
    }
    if (backTo) {
      const {from, to} = backTo.local.external;
      if (!backTo.restore()) return close();
      const range = rangesAt(code, [[from, to]]).next().value;
      const parent = mapTrail(backTo.parent, span => rangesAt(code, [span]).next().value);
      if (range) browse({range, local:backTo.local, entry:backTo.local.entry, parent, depth:backTo.depth});
      return;
    }
    if (local.external) {
      const {whole, expand} = local.external;
      const depth = active.depth;
      const parent = mapTrail(active.parent, range => {
        const start = textOffset(code, range);
        return [start, start + range.toString().length];
      });
      const restore = expand();
      if (!restore) return close();
      const range = rangesAt(code, [[whole.start, whole.end]]).next().value;
      if (range) browse({range, local:whole, entry:whole.entry, returning:true, backTo:{local, restore, parent, depth}});
      else restore();
      return;
    }
    const range = returning ? local.origin : rangesAt(code, [[local.start, local.end]]).next().value;
    if (range) browse({range, local, entry: local.entry, returning: !returning,
      parent:active.parent, depth:active.depth});
  };
  button.onclick = start;
  $("term-close").onclick = dismiss;
  prev.onclick = () => browse(adjacent(active.range.startContainer, active.range.startOffset, true));
  next.onclick = () => browse(adjacent(active.range.endContainer, active.range.endOffset));
  document.addEventListener("keydown", e => {
    if (e.key === "Escape" && active) {
      e.preventDefault(); // In fullscreen a second Escape closes the dialog.
      dismiss();
    } else if (e.key === "F2" && (active || code.contains(e.target) || button === e.target)) {
      e.preventDefault();
      start();
    } else if (card.contains(e.target) && ["ArrowLeft", "ArrowRight"].includes(e.key)) {
      e.preventDefault();
      (e.key === "ArrowLeft" ? prev : next).click();
    }
  });
  document.addEventListener("focusin", e => {
    if (returnFocus && !card.contains(e.target)) close();
  });
  document.addEventListener("pointerdown", e => {
    if (!card.contains(e.target)) close();
  });
  code.addEventListener("pointermove", e => {
    if (e.pointerType === "touch" || e.buttons || returnFocus || button.hidden) return;
    clearTimeout(timer);
    const scroll = code.scrollTop, left = code.scrollLeft, page = scrollY;
    timer = setTimeout(() => {
      if (code.scrollTop !== scroll || code.scrollLeft !== left || scrollY !== page) return;
      const hit = atPoint(e.clientX, e.clientY);
      if (!hit) return close();
      if (!active || hit.range.startContainer !== active.range.startContainer ||
          hit.range.startOffset !== active.range.startOffset || hit.fragment !== active.fragment) show(hit);
    }, 160);
  });
  function leave(e) {
    if (e.pointerType === "touch") return;
    clearTimeout(timer);
    if (!returnFocus && active) timer = setTimeout(close, 230);
  }
  code.addEventListener("pointerleave", leave);
  card.addEventListener("pointerleave", leave);
  card.addEventListener("pointerenter", () => clearTimeout(timer));
  function onScroll() {
    if (active && (code.scrollTop !== active.scroll || code.scrollLeft !== active.left || scrollY !== active.page)) close();
  }
  code.addEventListener("scroll", onScroll);
  window.addEventListener("scroll", onScroll);
  window.addEventListener("resize", close);
  return {atPoint, show, close, setExcerpt(context) { excerpt = context; }, setVersion(version, resolve, guard) {
    close();
    resolveCall = resolve;
    resolveGuard = guard;
    excerpt = null;
    button.hidden = version !== languageVersion;
    if (button.hidden) code.removeAttribute("aria-describedby");
    else code.setAttribute("aria-describedby", "term-tip");
  }};
}
