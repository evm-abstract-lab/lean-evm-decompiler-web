import {rangesAt, revealText} from "./lang-help.js";

// Entry paths are observations. A selected branch can omit the common
// prologue or continuation. The downloaded documents always stay intact.
const $ = id => document.getElementById(id);
const countText = n => n.toLocaleString("zh-CN");
const encoder = new TextEncoder();

// Highlight ranges on the existing text, without adding syntax nodes
// to the source map. Bound the number of live ranges on large files.
const tones = ["section-literal", "section-keyword", "section-fn", "section-effect"];
function clearSyntax() {
  for (const tone of tones) CSS.highlights?.delete(tone);
  CSS.highlights?.delete("section-route");
}

function syntax(code, text) {
  clearSyntax();
  if (!CSS.highlights) return;
  const spans = [], kinds = [], buckets = tones.map(() => new Highlight());
  const expression = text.length < 85000 ?
    /((?:ascii|hex)?"[^"\n]*"|\b0x[0-9a-f]+\b)|(\b(?:fn|let|mut|if|else|loop|continue|break|return|stop|revert|invalid)\b|\|\||&&)|\b(f\d+)(?=\()|\b(evm\.(?:sstore|tstore|(?:emit|log)[0-4]|delegatecall_into|staticcall_into|callcode_into|create2?|selfdestruct))(?=\()/g :
    /("[^"\n]*")|(\bfn\b)|\b(f\d+)(?=\()/g;
  for (const match of text.matchAll(expression)) {
    if (text.length >= 85000 && match[1]) continue;
    spans.push([match.index,match.index+match[0].length]);
    kinds.push(match[1] ? 0 : match[2] ? 1 : match[3] ? 2 : 3);
    if (spans.length === 4800) break;
  }
  let i = 0;
  for (const range of rangesAt(code,spans)) buckets[kinds[i++]].add(range);
  for (const [i,h] of buckets.entries()) {
    h.priority = -1;
    CSS.highlights.set(tones[i],h);
  }
}

function clip(view, lo, hi) {
  const root = {lo, hi, children: []};
  const work = [view.root];
  while (work.length) {
    const item = work.pop();
    if (item.lo >= hi || item.hi <= lo) continue;
    if (item.loc && item.lo >= lo && item.hi <= hi) {
      root.children.push(item);
      continue;
    }
    for (let i = item.children.length - 1; i >= 0; i--) work.push(item.children[i]);
  }
  // Strip only the shared margin of an entry arm. The remaining intervals
  // keep their global UTF-8 offsets, including on the metered projection.
  let indent = 0;
  while (lo > indent && view.bytes[lo - indent - 1] === 32) indent++;
  if (lo > indent && view.bytes[lo - indent - 1] !== 10) indent = 0;
  const margin = "\n" + " ".repeat(indent);
  const slice = indent ? (from, to) => view.slice(from, to).replaceAll(margin, "\n") : view.slice;
  return {...view, root, slice};
}

function messageOf(body) {
  const last = body.slice(body.lastIndexOf("\n") + 1).trimStart();
  const found = /^abi\.error_(?:words|copy)_window\(x\d+, x\d+, ascii"([^"]+)"/.exec(last);
  if (found) return found[1].length > 90 ? found[1].slice(0,87) + "…" : found[1];
}

function labelOf(body, message, def) {
  if (message) return "错误消息 · " + message;
  if (def.paddedRange) return "按长度补齐最后一个字 · 返回偏移、长度和缓冲区";
  if (def.composed) return "先调用 f" + def.composed.callee + " · 接着使用数值和缓冲区";
  if (def.cursor) return "连续计算偏移 · x0 + " + def.cursor.sum;
  if (def.boundRead === "index") return "索引检查 · x2 是否小于从偏移 x1 读取的长度";
  if (def.boundRead === "nonempty") return "非空检查 · 从偏移 x1 读取长度";
  if (def.boundRead === "last") return "返回非空标志和最后一个索引";
  if (def.wordPair) return "按 x1、x2 依次读两个 32 字节的字";
  if (def.ordered && def.failure) return "按最先失败的条件选择回退数据";
  if (def.wordAddress) return "按索引读 32 字节 · 基址 x" + def.wordAddress.base + "，索引 x" + def.wordAddress.index;
  if (def.replyBuffer) return "保存返回数据 · 空时保留缓冲区，偏移为 " + def.sentinel +
    " · 非空时写入长度和原始字节";
  if (def.indexed) return "循环更新缓冲区 · 每轮写回索引和缓冲区，" +
    (def.imageOnly ? "返回缓冲区" : "返回循环变量和缓冲区");
  if (def.copyImage) return "向前复制整字 · 每次 32 字节，返回更新后的缓冲区";
  if (def.copyWindow) return "向前复制整字 · 每次 32 字节，返回起点、长度和更新后的缓冲区";
  if (def.copySuffix) return "向前复制整字 · 每次 32 字节，后续操作沿用循环写入的结果";
  if (def.wordCopy) return "向前复制整字 · 每次 32 字节，返回两个游标、剩余长度和更新后的缓冲区";
  if (body === "unpack_bytes<uint256>(slice_zero_padded(x0, x1, 32))")
    return "从偏移 x1 读取 32 字节 · 右侧补零";
  const pack = /^\(hex"([a-f\d]{8})" \+\+ pack_bytes<uint256>\(x0\)\)$/.exec(body);
  if (pack) return "前缀 0x" + pack[1] + " 与一个 uint256";
  if (def.checked) {
    const role = def.buffered && body.includes("slice_zero_padded(") ? "检查缓冲区并取值" : "检查条件并取值";
    return role + " · 返回 uint256 和成功标志，标志为 false 时调用方回滚";
  }
  if (body.startsWith("if ")) {
    const test = body.slice(3, body.indexOf(" {\n"));
    const swap = /^if [^{}\n]+ \{\n +\((x\d+|0x[\da-f]+), (x\d+|0x[\da-f]+)\)\n +\} else \{\n +\(\2, \1\)\n +\}$/.exec(body);
    return "条件选择 · " + (test.length > 78 ? test.slice(0,75) + "…" : test) +
      (swap && swap[1] !== swap[2] ? " · 两项换序" : "");
  }
  if (body.includes('"')) body = body.replace(/"[^"\n]*"/g, '""');
  if (body === "slice(x1, 0, x0)") return "转发调用返回数据";
  if (body.includes("slot.mapping(")) return "映射槽计算";
  if (body.includes("slot.array(")) return "数组槽计算";
  if (body.includes("evm.keccak256(")) return "编码与 Keccak";
  if (body.includes("storage.bytes_length(")) return "存储字节长度";
  if (body.includes("abi.packed_store<bytes4")) {
    const prefix = /abi\.packed_store<bytes4(?:, \w+)*>\(x\d+, x\d+, \(0x([\da-f]{1,8}) << 224\)/.exec(body);
    return prefix ? "打包四字节前缀 0x" + prefix[1].padStart(8, "0") : "含四字节前缀的编码";
  }
  if (body.includes("abi.packed_store<")) return "打包写入";
  if (body.includes("overlay(")) return "缓冲区写入";
  if (body.includes("slice_zero_padded(")) return "缓冲区读取";
  if (body.includes("evm.exp(")) return "含幂运算的计算";
  if (body.includes("cast<address>")) return "地址转换";
  return "共享计算";
}

const operations = {
  call_into: "外部调用", staticcall_into: "静态调用", delegatecall_into: "委托调用",
  callcode_into: "CALLCODE", sstore: "写存储", tstore: "写瞬态存储",
  create: "创建合约", create2: "创建合约",
  create_from: "创建合约", create2_from: "创建合约", selfdestruct: "SELFDESTRUCT",
  return: "返回", stop: "停止", loop: "循环", revert: "回滚", invalid:"无效指令",
  bad_jump:"无效跳转", bad_branch:"无效分支", stack_underflow:"栈下溢"
};

// These are landmarks in the current text, not dynamic operation counts.
// Ignore quotes and whole identifiers which merely contain a keyword.
function landmarks(text, offset, helpers, visit) {
  const token = /"[^"\n]*"|\b(?:evm\.(call_into|staticcall_into|delegatecall_into|callcode_into|sstore|tstore|(?:emit|log)[0-4]|create2?(?:_from)?|selfdestruct|bad_jump|bad_branch|stack_underflow)\(|(return|stop|loop|revert|invalid)\b|(f\d+)\()/g;
  let line = 1, last = 0, byte = offset, items = 0;
  const ascii = !/[^\x00-\x7f]/.test(text);
  for (const hit of text.matchAll(token)) {
    if (hit[0][0] === '"') continue;
    const name = hit[1] || hit[2] || hit[3];
    if (hit[3] && (text.slice(hit.index - 3, hit.index) === "fn " || !helpers.has(name))) continue;
    const part = text.slice(last, hit.index);
    byte += ascii ? part.length : encoder.encode(part).length;
    for (let i = part.indexOf("\n"); i >= 0; i = part.indexOf("\n", i + 1)) line++;
    last = hit.index;
    const label = operations[name] || (/^(?:emit|log)[0-4]$/.test(name) ? "日志" : name);
    let summary = hit[3] ? " · " + helpers.get(name).label :
      name === "revert" ? text.slice(last, last + 130).match(/^revert abi\.error_\w+\(buffer, ascii"([^"]{1,90})"/)?.[1] :
      hit[1] ? " · evm." + name : "";
    if (name === "revert") {
      const ref = /^revert (f\d+)\(/.exec(text.slice(last,last + 32));
      if (ref) {
        const fn = helpers.get(ref[1]);
        summary = fn?.message || fn?.label;
      } else if (/^revert hex""(?= \}|[);\n]|$)/.test(text.slice(last,last + 16))) summary = "空数据";
      if (summary) summary = " · " + summary;
    }
    visit(line, label + (summary || ""), byte, byte + hit[0].length, hit[3], name, hit.index);
    if (++items === 1024) break;
  }
  return items;
}

// A compact index into the exact current projection. It has no control-flow
// interpretation. Use the validated byte range to navigate, even when two
// operations have identical text or share a source program counter.
const categories = [
  ["main", "关键操作"], ["fail", "回滚与异常"], ["calls", "调用与创建"], ["write", "写入"],
  ["logs", "日志"], ["exit", "正常退出"], ["loop", "循环"], ["all", "全部"]
];

function category(kind) {
  if (kind === "return" || kind === "stop") return "exit";
  if (kind === "revert" || kind === "invalid" || kind === "bad_jump" ||
      kind === "bad_branch" || kind === "stack_underflow") return "fail";
  if (kind === "loop") return "loop";
  if (kind === "sstore" || kind === "tstore") return "write";
  if (/^(?:emit|log)[0-4]$/.test(kind)) return "logs";
  return "calls";
}

// A hint is local to this particular token in this projection. Only accept
// the codec's single expression, or a block with exactly one exit. Never
// search upwards for a plausible branch or reconstruct a path predicate.
const meter = /@gas\((?:[\w ,]|\([\w ,]+\))+\) /g;
const meters = new RegExp("^(?:" + meter.source + ")+");
function oneOperand(text) {
  if (!text || /[";{}\n]|\b(?:let|mut|if|else|revert|return|stop|invalid)\b|\/\/|\/\*/.test(text)) return false;
  let depth = 0;
  for (let i = 0; i < text.length; i++) {
    if (text[i] === "(") depth++;
    else if (text[i] === ")") {
      if (--depth < 0 || !depth && i !== text.length - 1) return false;
    } else if (!depth && !/[\w@.!]/.test(text[i])) return false;
  }
  return depth === 0;
}

function guardAt(source, index) {
  const before = source.slice(Math.max(0, index - 1024), index);
  const after = source.slice(index, index + 512);
  const newline = before.lastIndexOf("\n"), end = after.indexOf("\n");
  if ((newline < 0 && before.length < index) || (end < 0 && index + after.length < source.length)) return;
  let head = before.slice(newline + 1).trimStart().replace(meters, "");
  let tail = end < 0 ? after : after.slice(0, end);
  if (!head || head.startsWith("@frame(")) {
    // A three-line arm must open immediately above and close immediately
    // below. An annotated error frame has already passed projection checks.
    const prev = before.slice(0, newline), at = prev.lastIndexOf("\n");
    const next = after.slice(end + 1);
    if (newline < 0 || (at < 0 && before.length < index) || end < 0 ||
        (!next.includes("\n") && index + after.length < source.length) || !/^ *\};?(\n|$)/.test(next)) return;
    if (head && (!tail.startsWith("revert abi.error_") ||
        !/^@frame\(x\d+\) @base @arg @size @data @reload (?:@delta )?@length $/.test(head.replaceAll(meter, "")))) return;
    head = prev.slice(at + 1).trimStart().replace(meters, "") + " ";
    tail += " }";
  }
  const short = /^\((.+) (&&|\|\|) (.*)$/.exec(head);
  const block = /^if (.+) \{ (.*)$/.exec(head);
  if ((!short && !block) || (short ? short[3] : block[2]).replace(meters, "")) return;
  const op = short ? short[2] : "if", condition = short ? short[1] : block[1];
  const close = short ? ")" : " }";
  tail = tail.replace(/;$/, "");
  if (!tail.startsWith("revert ") || !tail.endsWith(close) ||
      condition.length > 180 || !oneOperand(condition.replace(meters, ""))) return;
  const data = tail.slice(7, -close.length);
  if (!/^hex"(?:[a-f0-9]{2})*"$/.test(data) &&
      !/^abi\.error_(?:copy|words)\(buffer, (?:ascii"[^"]*"|hex"[a-f0-9]*")\)$/.test(data) &&
      !(/^f\d+\(/.test(data) && oneOperand(data))) return;
  return {op, condition, when:op === "&&" || op === "if", short:!!short};
}

// Describe only closed operands in a short lexical prefix of this
// view. All words in a label must resolve here, including the mapping root.
// Keep the load's own binder and never call it the current storage value.
function storageHint(source, row) {
  const limit = Math.max(0, row.index - 6144);
  const prefix = source.slice(limit, row.index);
  if (limit && !prefix.includes("\n")) return;
  const lines = prefix.slice(limit ? prefix.indexOf("\n") + 1 : 0).split("\n").slice(-48);
  if (lines.pop().trimStart().replace(meters, "")) return;
  let locals = new Map();
  const scopes = [];
  function word(text, depth = 0) {
    if (depth > 5) return;
    if (/^(?:\d{1,15}|0x[0-9a-f]{1,12})$/.test(text)) return text;
    if (text === "evm.caller()") return "调用者";
    if (text === "evm.callvalue()") return "调用金额";
    if (text === "evm.address()") return "当前地址";
    const head = /^abi\.head\((\d{1,5})\)$/.exec(text);
    if (head) return "参数字 " + head[1];
    const arg = /^cast<address>\((.+)\)$/.exec(text);
    if (arg) {
      const v = word(arg[1],depth+1);
      if (v && v.length <= 36) return "地址(" + v + ")";
      return;
    }
    const pair = /^slot\.mapping\((.+), ([^,]+)\)$/.exec(text);
    if (pair) {
      const root = word(pair[1],depth+1), key = word(pair[2],depth+1);
      if (root && key && root.length + key.length <= 42) return root + "[" + key + "]";
      return;
    }
    return locals.get(text)?.word;
  }
  function plain(row) {
    return row.trim().replace(meters, "").replaceAll(/@use\((x\d+)\)/g, "$1");
  }
  for (const line of lines) {
    const stmt = plain(line);
    const binding = /^(?:let|@inline) (x\d+) = ([^;{}"]+);$/.exec(stmt);
    if (binding) {
      const value = binding[2].replace(meters, "");
      const load = /^evm\.([st])load\((.+)\)$/.exec(value);
      const v = word(value);
      if (load) locals.set(binding[1], {kind:load[1], slot:word(load[2])});
      else if (v) locals.set(binding[1], {word:v});
      else locals.delete(binding[1]);
      continue;
    }
    // Enter a branch with its incoming locals. Closing the expression
    // hides any previous definition of the result, even if the arms agree.
    const core = stmt.replaceAll(meter, "");
    const branch = /^(?:let (x\d+) = )?if [^{};"]+ \{$/.exec(core);
    // A short circuit may bind locals in its right operand. Only its
    // own closing delimiter restores the names visible before the test.
    const short = /^let (x\d+) = \(([^{};"]+) (?:&&|\|\|) \{$/.exec(core);
    const parent = scopes.at(-1);
    if (branch || (short && oneOperand(short[2]))) {
      scopes.push({before:locals, result:(branch || short)[1], close:branch ? "};" : "});"});
      locals = new Map(locals);
    } else if (core === "} else {" && parent?.close === "};") {
      locals = new Map(parent.before);
    } else if (core === parent?.close) {
      const {before, result} = scopes.pop();
      locals = before;
      if (result) locals.delete(result);
    } else if (/^if [^{};"]+ \{ (?:revert hex""|invalid) \};$/.test(core)) {
      continue;
    } else if (!/^evm\.[st]store\([^{};"]+\);$/.test(core)) {
      // An unsupported binder or expression supplies no local facts.
      // Retain an outer scope only when this line has no block boundary.
      locals.clear();
      if (/[{}]/.test(core)) scopes.length = 0;
    }
  }
  const tail = source.slice(row.index, row.index + 512);
  const eol = tail.indexOf("\n");
  if (eol < 0 && row.index + tail.length < source.length) return;
  const store = /^evm\.([st])store\((.+), (.+)\);?$/.exec(plain(eol < 0 ? tail : tail.slice(0,eol)));
  if (!store || store[1] + "store" !== row.kind) return;
  const slot = word(store[2]);
  if (!slot) return;
  let value = word(store[3]);
  const change = /^\((x\d+) ([+-]) (.+)\)$/.exec(store[3]);
  if (change) {
    const read = locals.get(change[1]), delta = word(change[3]);
    if (read?.kind === store[1] && read.slot === slot && delta)
      value = "该槽读值 " + change[1] + " " + (change[2] === "+" ? "+" : "−") + " " + delta;
  }
  if (!value || slot.length + value.length > 72) return;
  const kind = store[1] === "t" ? "瞬态" : "";
  return kind + (slot.endsWith("]") ? "映射 " : "槽 ") + slot + " ← " + value;
}

function outlineRow(source, row, i) {
  const item = document.createElement("button");
  item.type = "button";
  item.dataset.row = String(i);
  item.setAttribute("aria-controls", "formal-code");
  const at = document.createElement("span"), label = document.createElement("span");
  const snippet = document.createElement("code");
  at.textContent = row.line + " 行";
  label.textContent = row.name.split(" · evm.", 1)[0];
  const text = source.slice(row.index, row.index + 180).split("\n", 1)[0].trimEnd();
  const guard = row.guard || row.kind === "revert" && guardAt(source, row.index);
  item.append(at, label);
  if (guard) {
    const dir = document.createElement("span");
    const ref = /^revert (f\d+)\(/.exec(text);
    if (ref) label.textContent = label.textContent.replace(/^回滚/, "回滚 " + ref[1]);
    const when = guard.when ? "为真" : "为假";
    dir.className = "guard-direction";
    dir.textContent = guard.op + (guard.short ? " 左侧" : " 条件") + when;
    snippet.className = "guard-condition";
    snippet.textContent = guard.condition;
    const hint = "语法线索 · " + guard.op + " 中 " + guard.condition + " " + when +
      "（" + guard.when + "）时进入" + (guard.short ? "右侧" : "分支") + (guard.detail || "");
    item.title = hint + "\n" + text;
    item.setAttribute("aria-label", at.textContent + "，" + label.textContent + "。" + hint);
    item.append(dir);
  } else {
    const hint = row.group === "write" && storageHint(source, row);
    if (hint) {
      const detail = document.createElement("span");
      detail.className = "storage-hint";
      detail.textContent = hint;
      item.append(detail);
      item.title = "语法线索 · " + hint + "\n" + text;
    }
    snippet.textContent = text.length === 180 ? text.slice(0,177) + "…" : text;
  }
  item.append(snippet);
  return item;
}

function operationOutline(signal, reveal) {
  const toggle = $("outline-toggle"), box = $("section-outline");
  const menu = $("outline-options"), body = $("outline-rows"), note = $("outline-note");
  let rows = [], opened = false, preference = "main", last, source = "", truncated = false;
  function reset() {
    menu.replaceChildren();
    body.replaceChildren();
    note.textContent = "";
    last = null;
  }
  function repaint() {
    reset();
    toggle.hidden = !rows.length;
    toggle.setAttribute("aria-expanded", String(opened && rows.length > 0));
    box.hidden = !(opened && rows.length);
    if (box.hidden) return;
    const counts = {main:0, all:rows.length};
    for (const row of rows) {
      counts[row.group] = (counts[row.group] || 0) + 1;
      if (row.group !== "fail") counts.main++;
    }
    const summary = counts.main > 0 && counts.main < counts.all;
    const available = preference === "main" ? summary : counts[preference];
    const selected = available ? preference : summary ? "main" : "all";
    for (const [id, title] of categories) {
      if (!counts[id] || id === "main" && counts.main === counts.all) continue;
      const item = document.createElement("button");
      item.type = "button";
      item.dataset.group = id;
      item.setAttribute("aria-pressed", String(selected === id));
      item.textContent = title + " " + countText(counts[id]);
      menu.append(item);
    }
    filter(selected);
  }
  function filter(selected) {
    last = null;
    note.textContent = (truncated ? "仅列出前 1,024 个定位点中的操作。" : "") +
      (selected === "main" ? "关键操作省略回滚与异常。" : "") + "语法线索 · 分支可能互斥。↑↓ 按行定位。";
    const batch = document.createDocumentFragment();
    rows.forEach((row, i) => {
      if (selected !== "all" && (selected === "main" ? row.group === "fail" : row.group !== selected)) return;
      // Build only visible rows. Reuse them until closing the outline
      // or rendering a different excerpt or price projection.
      const item = row.button ??= outlineRow(source, row, i);
      item.removeAttribute("aria-current");
      item.tabIndex = batch.firstElementChild ? -1 : 0;
      batch.append(item);
    });
    body.replaceChildren(batch);
    body.scrollTop = 0;
  }
  toggle.addEventListener("click", () => {
    opened = !opened;
    if (!opened) for (const row of rows) row.button = null;
    repaint();
  }, {signal});
  menu.addEventListener("click", e => {
    const item = e.target.closest("button[data-group]");
    if (!item) return;
    preference = item.dataset.group;
    if (item.getAttribute("aria-pressed") === "true") return;
    menu.querySelector('[aria-pressed="true"]').setAttribute("aria-pressed", "false");
    item.setAttribute("aria-pressed", "true");
    filter(preference);
  }, {signal});
  function choose(item) {
    last?.removeAttribute("aria-current");
    (last || body.firstElementChild).tabIndex = -1;
    last = item;
    item.tabIndex = 0;
    item.setAttribute("aria-current", "location");
  }
  body.addEventListener("click", e => {
    const item = e.target.closest("button[data-row]");
    if (!item) return;
    choose(item);
    item.scrollIntoView({block:"nearest", inline:"nearest"});
    const row = rows[Number(item.dataset.row)];
    reveal(row.from, row.to, row.kind);
  }, {signal});
  body.addEventListener("keydown", e => {
    const item = e.target.closest("button[data-row]");
    if (!item || e.altKey || e.ctrlKey || e.metaKey || e.shiftKey) return;
    const next = {ArrowDown:item.nextElementSibling, ArrowUp:item.previousElementSibling,
      Home:body.firstElementChild, End:body.lastElementChild}[e.key];
    if (!next) return;
    e.preventDefault();
    next.focus();
    next.click();
  }, {signal});
  signal.addEventListener("abort", () => {
    box.hidden = toggle.hidden = true;
    reset();
  }, {once:true});
  return (text, items, capped, from) => {
    const prev = last && rows[Number(last.dataset.row)];
    const top = prev ? body.scrollTop : 0;
    source = text;
    rows = items;
    truncated = capped;
    repaint();
    if (!prev || from == null) return;
    const index = rows.findIndex(row => row.from === from && row.kind === prev.kind);
    const item = body.querySelector('[data-row="' + index + '"]');
    if (!item) return;
    choose(item);
    body.scrollTop = top;
    return rows[index];
  };
}

function option(parent, key, label) {
  const item = document.createElement("option");
  item.value = key;
  item.textContent = label;
  parent.append(item);
  return item;
}

function group(parent, label) {
  const row = document.createElement("optgroup");
  row.label = label;
  parent.append(row);
  return row;
}

export function mountSections(model, code, actions, signal, restore) {
  const panel = $("section-nav"), select = $("section-select"), jump = $("section-jump");
  const toggle = $("toggle-sections");
  const back = $("section-back"), all = $("section-all"), size = $("section-size");
  const message = $("section-context");
  const {layouts, functions: defs = [], regions = [], reading, full} = model;
  panel.hidden = true;
  toggle.hidden = true;
  panel.classList.remove("revealed");
  toggle.setAttribute("aria-expanded","false");
  select.replaceChildren();
  jump.replaceChildren();
  delete code.dataset.section;
  clearSyntax();
  CSS.highlights?.delete("section-target");
  const arms = layouts?.filter(item => item.branch) ?? [];
  $("outline-toggle").hidden = $("section-outline").hidden = true;
  if (!reading) return;
  const total = reading.lines(0, reading.root.hi).count;
  if (!defs.length && !arms.length && !regions.length && total < 12) return;
  const outline = operationOutline(signal, mark);
  toggle.hidden = false;
  toggle.onclick = () => {
    toggle.setAttribute("aria-expanded", String(panel.classList.toggle("revealed")));
  };

  const parts = new Map(), helpers = new Map(), entries = new Map(), transfers = [];
  const callers = new Map();
  const entire = {id:"all", label:"完整程序", start:0, end:full.root.hi, readingStart:0, readingEnd:reading.root.hi};
  function add(parent, part) {
    part.count = reading.lines(part.readingStart, part.readingEnd).count;
    const calls = part.def ? " · " + countText(part.def.calls.length) + " 处调用" : "";
    part.option = option(parent, part.id, part.label + calls + " · " + countText(part.count) + " 行");
    if (part.def) {
      part.option.id = "section-" + part.id;
      part.option.dataset.summary = part.label + calls;
    }
    parts.set(part.id, part);
  }
  add(select, entire);
  if (defs.length) {
    const last = defs.at(-1).body;
    add(select, {...entire, id:"main", label:"主程序", start:last.end + 4, readingStart:last.readingEnd + 4});
  }
  const intro = model.intro && {...model.intro, id:"intro", label:"首次分派前"};
  if (intro) add(select, intro);
  if (arms.length) {
    const head = group(select, "推断的入口分支 · " + arms.length);
    for (const [i, item] of arms.entries()) {
      const id = "arm-" + i;
      const part = {...item.branch, id, selector:item.selector,
        label:"入口 " + item.selector + (item.branch.shared ? "（共用）" : "")};
      add(head, part);
      entries.set(item.selector, part);
    }
  }
  if (defs.length) {
    const head = group(select, "提取的纯函数 · " + defs.length + " · 角色为语法线索");
    for (const def of defs) {
      const id = "f" + def.id, body = def.body;
      const source = reading.slice(body.readingStart, body.readingEnd);
      const message = messageOf(source);
      const title = labelOf(source, message, def);
      const part = {id, start:def.start, end:body.end + 2, readingStart:def.readingStart,
        readingEnd:body.readingEnd + 2, label:id + " · " + title, def};
      add(head, part);
      helpers.set(id, {part, label:title, message});
      if (def.parents) {
        for (const [use, owner] of def.parents) callers.set(use, "f" + owner.id);
      }
    }
  }
  if (regions.length) {
    const head = group(select, "共享分支 · " + regions.length);
    for (const region of regions) {
      const id = "route-" + region.tag;
      const kept = region.preserved === 1 ? " · 沿用 x1" :
        region.preserved ? " · 沿用 x1..x" + region.preserved : "";
      const part = {...region.body, id, region, label:"分支 " + region.tag + " · PC " + region.pc + kept};
      add(head, part);
      for (const use of region.jumps) transfers.push({use, part});
    }
    transfers.sort((a,b) => a.use.start - b.use.start);
  }

  // Body intervals are disjoint and ordered, even when the same PC
  // occurs more than once with different incoming argument layouts.
  function containing(item) {
    const caller = callers.get(item);
    if (caller) return parts.get(caller);
    let lo = 0, hi = regions.length;
    while (lo < hi) {
      const mid = (lo + hi) >>> 1;
      if (regions[mid].body.end <= item.start) lo = mid + 1;
      else hi = mid;
    }
    const region = regions[lo];
    if (region && region.body.start <= item.start && item.end <= region.body.end)
      return parts.get("route-" + region.tag);
    for (const p of entries.values()) if (p.start <= item.start && item.end <= p.end) return p;
    if (intro && intro.start <= item.start && item.end <= intro.end) return intro;
  }

  const stack = [];
  const focus = total >= 1000 && (arms.length > 1 || regions.length);
  // With a pure zero initializer, the first useful code is at the
  // single transfer. Keep guards, reads and nonzero arguments in view.
  let initialTarget;
  if (focus && !arms.length && intro && intro.count === 2) {
    const setup = reading.slice(intro.readingStart, intro.readingEnd);
    const zero = /^mut buffer = hex"";\nmut (?:x0 = 0|\(x0(?:\.\.x\d+|, x1)\) = \(0(?:, 0)+\));$/;
    if (zero.test(setup)) {
      const edges = transfers.filter(({use}) => intro.start <= use.start && use.end <= intro.end);
      if (edges.length === 1 && edges[0].part.region.tag === 0) initialTarget = edges[0].part;
    }
  }
  // Pick the existing part before the first render. A deep link doesn't
  // leave a default excerpt on the back stack or move keyboard focus.
  const first = parts.get(restore) || entries.get(actions.entry?.selector) ||
    (focus && (parts.get("arm-0") || initialTarget || intro)) || entire;
  let active = first, view, metered, list = [], outgoing = [], anchor, restored;
  function show(part, remember = true, call) {
    if (!part || part === active) return;
    if (remember) {
      // A temporary caller can display an arm other than the linked entry.
      stack.push({part:active, linkedSelector:actions.entry?.selector,
        left:code.scrollLeft, top:code.scrollTop, metered, call});
      if (stack.length > 48) stack.shift();
    }
    anchor = null;
    active = part;
    actions.change();
    code.scrollTo(0,0);
  }
  function mark(from, to, kind) {
    const target = actions.range(view, from, to);
    // Carry an outline selection through a gas toggle only via a paired occurrence
    // beginning at this exact token. Equal text or a row number won't do.
    const id = kind && target.startContainer.parentElement.closest(".occurrence")?.dataset.occurrence;
    const loc = id && model.occurrences.get(id);
    highlight(target, loc && location(loc)[0] === from ? {row:loc} : null);
  }
  function markCall(call) {
    // Helper invocations have paired spans of their own, outside the outline.
    highlight(actions.range(view, ...location(call)), {call});
  }
  function highlight(target, position) {
    anchor = position;
    if (CSS.highlights) CSS.highlights.set("section-target", new Highlight(target));
    actions.reveal(target);
  }
  function location(item) {
    return metered ? [item.start, item.end] : [item.readingStart, item.readingEnd];
  }
  // Inspect visibility before the old DOM is discarded. Leave a deliberate
  // pan, a source selection or the ABI inspector in charge of its own view.
  let follow = false;
  $("toggle-gas").addEventListener("click", () => {
    const hit = anchor && CSS.highlights?.get("section-target")?.values().next().value;
    if (!hit || !$("source-panel").hidden || !$("abi-layouts").hidden) return;
    const pane = code.getBoundingClientRect(), rect = hit.getBoundingClientRect();
    follow = rect.left >= pane.left && rect.right <= pane.right &&
      rect.top >= pane.top && rect.bottom <= pane.bottom;
  }, {capture:true, signal});
  function tagRange(edge) {
    const start = location(edge.use)[0];
    const lo = start + (view.bytes[start] === 40 ? 1 : 0);
    return actions.range(view, lo, lo + String(edge.part.region.tag).length);
  }
  function visitCall(use) {
    const caller = containing(use) || parts.get("main") || entire;
    const fromHelper = active.def;
    show(caller);
    if (fromHelper) markCall(use);
    else mark(...location(use));
  }
  function fillJumps() {
    const label = option(jump, "", "操作定位");
    list = [];
    restored = null;
    outgoing = active.region || active.selector || active === intro ? transfers.filter(({use}) =>
      active.start <= use.start && use.end <= active.end) : [];
    function link(parent, text, run) {
      option(parent, String(list.length), text);
      list.push(run);
    }
    if (active.def) {
      outline("", [], false);
      const first = group(jump, "回到调用点");
      // Calls are ordered in both projections. Count only the new lines
      // since the last visit to the same caller, even for large functions.
      const cursors = new Map();
      for (const [i, use] of active.def.calls.entries()) {
        const parent = containing(use) || parts.get("main");
        const at = location(use)[0];
        const previous = cursors.get(parent) || {at:location(parent)[0], line:1};
        const line = previous.line + (metered ? full : reading).lines(previous.at, at).count - 1;
        cursors.set(parent, {at, line});
        link(first, (i+1) + " · " + (parent.selector || parent.label) + " · " + line + " 行", () => visitCall(use));
      }
      label.textContent = "调用位置 · " + list.length;
    } else {
      const original = metered ? full : reading;
      const [start,end] = location(active);
      const successors = new Map();
      for (const {use,part} of outgoing) if (!successors.has(part.id)) successors.set(part.id, {part,use});
      if (successors.size) {
        const next = group(jump, "继续到共享分支");
        for (const {part,use} of successors.values()) {
          const line = original.lines(start, location(use)[0]).count;
          link(next, line + " 行 → " + part.label, () => part === active ? mark(...location(use)) : show(part));
        }
      }
      const origins = active.region?.jumps;
      if (origins?.length) {
        const previous = group(jump, "回到传入位置");
        for (const [i,use] of origins.entries()) {
          const parent = containing(use);
          link(previous, (i+1) + " · " + (parent?.selector || parent?.label || "主程序"), () => visitCall(use));
        }
      }
      const positions = group(jump, "按当前片段的行号定位");
      const source = original.slice(start,end), rows = [];
      const n = landmarks(source,start,helpers,(line,name,from,to,helper,kind,index) => {
        if (!helper) {
          const pair = model.guards?.[metered ? "full" : "reading"].get(from);
          const guard = pair && {op:pair.keyword, when:pair.when,
            condition:metered ? pair.priced : pair.condition,
            detail:"。左侧为" + (pair.pass ? "真" : "假") + "才检查右侧并计费。左侧失败对应 PC " +
              pair.pcs[0] + "，右侧失败对应 PC " + pair.pcs[1]};
          rows.push({line, name, from, to, index, kind, guard, group:category(kind)});
        }
        link(positions, line + " 行 · " + name, () => {
          if (!helper) return mark(from,to);
          const part = helpers.get(helper).part;
          const call = part.def.calls.find(use => location(use)[0] === from && location(use)[1] <= end);
          if (call) show(part, true, call);
        });
      });
      restored = outline(source, rows, n === 1024, anchor?.row && location(anchor.row)[0]);
      label.textContent = successors.size ? "后续分支 " + successors.size + " · 操作 " + countText(n) :
        "操作定位 · " + (n === 1024 ? "前 1,024" : countText(n));
    }
    // An earlier helper also has a call location inside its consumer.
    // Restore either kind of caller when the gas view changes.
    if (anchor?.call) {
      const [from,to] = location(anchor.call);
      restored = {from,to};
    }
    jump.disabled = list.length === 0;
  }
  function render(isFull) {
    metered = isFull;
    code.dataset.section = active.id;
    select.value = active.id;
    const base = metered ? full : reading;
    view = active === entire ? base : clip(base, ...location(active));
    all.disabled = active === entire;
    back.disabled = stack.length === 0;
    size.textContent = active === entire ? countText(total) + " 行" :
      countText(active.count) + " / " + countText(total) + " 行";
    size.title = "按阅读正文统计";
    jump.replaceChildren();
    fillJumps();
    message.textContent = outgoing.length ? "点击带下划线的编号前往后续分支" :
      active.region ? "来自 " + countText(active.region.jumps.length) + " 处传入位置" : active.selector ?
      (active.shared ? "共用分支节选，多个入口可能到达" : "入口分支节选，前后可能还有共用逻辑") :
      active.def ? "纯函数 · " + countText(active.def.calls.length) + " 个调用点" :
      defs.length ? "点击 f 编号查看纯函数" : arms.length ? "从菜单选择入口分支" : "按行定位操作";
    const next = outgoing[0]?.part;
    const target = active === initialTarget ? intro :
      next && next !== active && outgoing.every(e => e.part === next) ? next : null;
    if (target) {
      const visit = document.createElement("button");
      visit.type = "button";
      visit.textContent = target === intro ? "← 查看初始化" : "查看分支 " + target.region.tag + " →";
      visit.title = target.label + "。能否到达仍取决于前置条件。";
      visit.onclick = () => show(target);
      message.replaceChildren(visit);
    }
    panel.hidden = false;
    CSS.highlights?.delete("section-target");
    return view;
  }
  select.onchange = () => {
    const part = parts.get(select.value);
    show(part);
    if (part?.selector) actions.entry?.select(part.selector);
  };
  jump.onchange = () => {
    const run = list[jump.value];
    jump.value = "";
    run?.();
  };
  all.onclick = () => {
    const [from, end] = location(active);
    show(entire);
    const head = view.lines(from, end).firstEnd;
    if (from < head) mark(from, head);
  };
  back.onclick = event => {
    const dest = stack.pop();
    if (!dest) return;
    show(dest.part, false);
    if (event && actions.entry && dest.linkedSelector !== actions.entry.selector)
      actions.entry.select(dest.linkedSelector);
    if (dest.call) markCall(dest.call);
    else if (dest.metered === metered) code.scrollTo(dest.left, dest.top);
  };
  code.addEventListener("click", e => {
    if ((!helpers.size && !outgoing.length) || !window.getSelection()?.isCollapsed) return;
    const pos = document.caretPositionFromPoint?.(e.clientX, e.clientY);
    const node = pos?.offsetNode;
    if (node?.nodeType !== Node.TEXT_NODE || !code.contains(node)) return;
    const word = [...node.data.matchAll(/\bf\d+(?=\()|\b\d+\b/g)].find(m =>
      m.index <= pos.offset && pos.offset <= m.index + m[0].length);
    if (!word) return;
    const part = helpers.get(word[0])?.part;
    if (part === active || (!part && !outgoing.length)) return;
    const r = new Range();
    r.setStart(node,word.index);
    r.setEnd(node,word.index+word[0].length);
    const rect = r.getBoundingClientRect();
    if (e.clientX < rect.left || e.clientX > rect.right || e.clientY < rect.top || e.clientY > rect.bottom) return;
    if (!part) {
      // Only a validated transfer range can turn a number into a link.
      for (const edge of outgoing) {
        if (String(edge.part.region.tag) !== word[0]) continue;
        const range = tagRange(edge);
        if (range.compareBoundaryPoints(Range.START_TO_START,r) !== 0) continue;
        e.stopImmediatePropagation();
        show(edge.part);
        return;
      }
      return;
    }
    // A quoted payload can spell the same token. Only real calls and
    // declarations from the artifact qualify for this jump.
    const expected = [part,...part.def.calls].filter(it => {
      const [lo,hi] = location(it);
      return lo >= view.root.lo && hi <= view.root.hi;
    });
    const origin = expected.find(item => {
      const lo = location(item)[0] + (item === part ? 3 : 0);
      const range = actions.range(view,lo,lo + word[0].length);
      return range.compareBoundaryPoints(Range.START_TO_START,r) === 0;
    });
    if (!origin) return;
    e.stopImmediatePropagation();
    const open = () => show(part, true, origin === part ? undefined : origin);
    if (origin !== part && e.pointerType === "touch" && actions.previewCall?.(e, word[0], open)) return;
    open();
  }, {capture:true, signal});
  signal.addEventListener("abort", () => {
    clearSyntax();
    CSS.highlights?.delete("section-target");
    select.onchange = jump.onchange = back.onclick = all.onclick = toggle.onclick = null;
  }, {once:true});
  return {
    render,
    paint() {
      syntax(code,code.textContent);
      if (CSS.highlights && restored) {
        const range = actions.range(view, restored.from, restored.to);
        CSS.highlights.set("section-target", new Highlight(range));
        // An added @gas prefix can move the selected word off a phone
        // screen. Check both axes after the normal projection reflow.
        if (follow) queueMicrotask(() => {
          if (code.contains(range.startContainer)) revealText(code, range.getClientRects()[0]);
        });
      }
      follow = false;
      if (CSS.highlights && outgoing.length) {
        const marks = new Highlight();
        for (const edge of outgoing.slice(0,1024)) marks.add(tagRange(edge));
        CSS.highlights.set("section-route",marks);
      }
    },
    get view() { return view; },
    get current() { return active; },
    get selected() { return active.selector; },
    // Re-resolve the linked selector on a new gas policy. Preserve other
    // reading positions, including a temporary jump to a different caller.
    get restoreId() {
      return active.selector && active.selector === actions.entry?.selector ? undefined : active.id;
    },
    expand() {
      if (active === entire) return;
      const origin = active;
      show(entire);
      return () => {
        if (active !== entire || stack.at(-1)?.part !== origin) return false;
        back.onclick();
        return active === origin;
      };
    },
    reveal(item, followHelper = false) {
      const [lo,hi] = location(item);
      if (lo >= view.root.lo && hi <= view.root.hi) return;
      // A caller can pay for a choice computed inside a shared function.
      // Use the checked span. Local names can recur in many different arms.
      if (followHelper) {
        for (const {part} of helpers.values()) {
          const body = part.def.body;
          if (body.start <= item.start && item.end <= body.end) return show(part);
        }
      }
      show(((followHelper || regions.length) && containing(item)) || entire);
    },
    rename(selector, hint) {
      const part = entries.get(selector);
      if (part) part.option.textContent = part.label + " · " + hint + " · " + countText(part.count) + " 行";
    }
  };
}
