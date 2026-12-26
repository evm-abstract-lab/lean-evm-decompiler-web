import {rangesAt} from "./lang-help.js";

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
    /((?:ascii|hex)?"[^"\n]*"|\b0x[0-9a-f]+\b)|\b(fn|let|mut|if|unless|else|loop|continue|break|return|stop|revert|invalid)\b|\b(f\d+)(?=\()|\b(evm\.(?:sstore|tstore|emit[0-4]|delegatecall_into|staticcall_into|call_into|callcode_into|create2?|selfdestruct))(?=\()/g :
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

function labelOf(body, message) {
  if (message) return "错误消息 · " + message;
  const pack = /^\(hex"([a-f\d]{8})" \+\+ pack_bytes<uint256>\(x0\)\)$/.exec(body);
  if (pack) return "前缀 0x" + pack[1] + " 与一个 uint256";
  if (body.startsWith("if ")) {
    const test = body.slice(3, body.indexOf(" {\n"));
    return "条件选择 · " + (test.length > 78 ? test.slice(0,75) + "…" : test);
  }
  if (body === "slice(x1, 0, x0)") return "转发调用返回数据";
  if (body.includes("slot.mapping(")) return "映射槽计算";
  if (body.includes("slot.array(")) return "数组槽计算";
  if (body.includes("evm.keccak256(")) return "编码与 Keccak";
  if (body.includes("storage.bytes_length(")) return "存储字节长度";
  if (body.includes("abi.packed_store<bytes4")) return "含四字节前缀的编码";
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
  const token = /"[^"\n]*"|\b(?:evm\.(call_into|staticcall_into|delegatecall_into|callcode_into|sstore|tstore|emit[0-4]|create2?(?:_from)?|selfdestruct|bad_jump|bad_branch|stack_underflow)\(|(return|stop|loop|revert|invalid)\b|(f\d+)\()/g;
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
    const label = operations[name] || (name.startsWith("emit") ? "日志" : name);
    let summary = hit[3] ? " · " + helpers.get(name).label :
      name === "revert" ? text.slice(last, last + 130).match(/^revert abi\.error_\w+\(buffer, ascii"([^"]{1,90})"/)?.[1] :
      hit[1] ? " · evm." + name : "";
    if (name === "revert") {
      const ref = /^revert (f\d+)\(/.exec(text.slice(last,last + 32));
      if (ref) summary = helpers.get(ref[1])?.message;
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
  ["main", "关键操作"], ["calls", "调用与创建"], ["write", "写入"], ["logs", "日志"],
  ["exit", "正常退出"], ["fail", "回滚与异常"], ["loop", "循环"], ["all", "全部"]
];

function category(kind) {
  if (kind === "return" || kind === "stop") return "exit";
  if (kind === "revert" || kind === "invalid" || kind === "bad_jump" ||
      kind === "bad_branch" || kind === "stack_underflow") return "fail";
  if (kind === "loop") return "loop";
  if (kind === "sstore" || kind === "tstore") return "write";
  if (kind.startsWith("emit")) return "logs";
  return "calls";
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
    note.textContent = (truncated ? "仅列出前 1,024 个定位点中的操作。" : "") +
      (selected === "main" ? "关键操作省略回滚与异常。" : "") + "按当前片段的行号排列，分支可能互斥。";
    const batch = document.createDocumentFragment();
    rows.forEach((row, i) => {
      if (selected !== "all" && (selected === "main" ? row.group === "fail" : row.group !== selected)) return;
      const item = document.createElement("button");
      item.type = "button";
      item.dataset.row = String(i);
      item.setAttribute("aria-controls", "formal-code");
      const at = document.createElement("span"), label = document.createElement("span");
      const snippet = document.createElement("code");
      at.textContent = row.line + " 行";
      label.textContent = row.name.split(" · evm.", 1)[0];
      const text = source.slice(row.index, row.index + 180).split("\n", 1)[0].trimEnd();
      snippet.textContent = text.length === 180 ? text.slice(0,177) + "…" : text;
      item.append(at, label, snippet);
      batch.append(item);
    });
    body.append(batch);
    body.scrollTop = 0;
  }
  toggle.addEventListener("click", () => {
    opened = !opened;
    repaint();
  }, {signal});
  menu.addEventListener("click", e => {
    const item = e.target.closest("button[data-group]");
    if (!item) return;
    preference = item.dataset.group;
    repaint();
    menu.querySelector('[aria-pressed="true"]').focus({preventScroll:true});
  }, {signal});
  body.addEventListener("click", e => {
    const item = e.target.closest("button[data-row]");
    if (!item) return;
    last?.removeAttribute("aria-current");
    last = item;
    item.setAttribute("aria-current", "location");
    const row = rows[Number(item.dataset.row)];
    reveal(row.from, row.to);
  }, {signal});
  signal.addEventListener("abort", () => {
    box.hidden = toggle.hidden = true;
    reset();
  }, {once:true});
  return (text, items, capped) => {
    source = text;
    rows = items;
    truncated = capped;
    repaint();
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
  const entire = {id:"all", label:"完整程序", start:0, end:full.root.hi, readingStart:0, readingEnd:reading.root.hi};
  function add(parent, part) {
    part.count = reading.lines(part.readingStart, part.readingEnd).count;
    part.option = option(parent, part.id, part.label + " · " + countText(part.count) + " 行");
    parts.set(part.id, part);
  }
  add(select, entire);
  if (defs.length) {
    const last = defs.at(-1).body;
    add(select, {...entire, id:"main", label:"主程序", start:last.end + 4, readingStart:last.readingEnd + 4});
  }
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
    const head = group(select, "提取的纯函数 · " + defs.length);
    for (const def of defs) {
      const id = "f" + def.id, body = def.body;
      const source = reading.slice(body.readingStart, body.readingEnd);
      const message = messageOf(source);
      const title = labelOf(source, message);
      const part = {id, start:def.start, end:body.end + 2, readingStart:def.readingStart,
        readingEnd:body.readingEnd + 2, label:id + " · " + title, def};
      add(head, part);
      helpers.set(id, {part, label:title, message});
    }
  }
  if (regions.length) {
    const head = group(select, "共享分支 · " + regions.length);
    for (const region of [...regions].sort((a,b) => a.tag - b.tag)) {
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
    let lo = 0, hi = regions.length;
    while (lo < hi) {
      const mid = (lo + hi) >>> 1;
      if (regions[mid].body.end <= item.start) lo = mid + 1;
      else hi = mid;
    }
    const region = regions[lo];
    if (region && region.body.start <= item.start && item.end <= region.body.end)
      return parts.get("route-" + region.tag);
    return [...entries.values()].find(p => p.start <= item.start && item.end <= p.end);
  }

  const stack = [];
  const focus = total >= 1000 && (arms.length > 1 || regions.length);
  const first = parts.get(restore) || (focus && parts.get("arm-0")) || entire;
  let active = first, view, metered, list = [], outgoing = [];
  function show(part, remember = true) {
    if (!part || part === active) return;
    if (remember) {
      stack.push({part:active, left:code.scrollLeft, top:code.scrollTop, metered});
      if (stack.length > 48) stack.shift();
    }
    active = part;
    actions.change();
    code.scrollTo(0,0);
  }
  function mark(from, to) {
    const target = actions.range(view, from, to);
    if (CSS.highlights) CSS.highlights.set("section-target", new Highlight(target));
    actions.reveal(target);
  }
  function location(item) {
    return metered ? [item.start, item.end] : [item.readingStart, item.readingEnd];
  }
  function tagRange(edge) {
    const start = location(edge.use)[0];
    const lo = start + (view.bytes[start] === 40 ? 1 : 0);
    return actions.range(view, lo, lo + String(edge.part.region.tag).length);
  }
  function visitCall(use) {
    const caller = containing(use) || parts.get("main") || entire;
    show(caller);
    mark(...location(use));
  }
  function fillJumps() {
    const label = option(jump, "", "操作定位");
    list = [];
    outgoing = active.region || active.selector ? transfers.filter(({use}) =>
      active.start <= use.start && use.end <= active.end) : [];
    function link(parent, text, run) {
      option(parent, String(list.length), text);
      list.push(run);
    }
    if (active.def) {
      outline("", [], false);
      const first = group(jump, "回到调用点");
      for (const [i, use] of active.def.calls.entries()) {
        const parent = containing(use);
        link(first, (i+1) + " · " + (parent?.selector || parent?.label || "主程序"), () => visitCall(use));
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
        if (!helper) rows.push({line, name, from, to, index, group:category(kind)});
        link(positions, line + " 行 · " + name, () =>
          helper ? show(helpers.get(helper).part) : mark(from,to));
      });
      outline(source, rows, n === 1024);
      label.textContent = successors.size ? "后续分支 " + successors.size + " · 操作 " + countText(n) :
        "操作定位 · " + (n === 1024 ? "前 1,024" : countText(n));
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
    panel.hidden = false;
    CSS.highlights?.delete("section-target");
    return view;
  }
  select.onchange = () => show(parts.get(select.value));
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
  back.onclick = () => {
    const dest = stack.pop();
    if (!dest) return;
    show(dest.part, false);
    if (dest.metered === metered) code.scrollTo(dest.left, dest.top);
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
    if (!expected.some(item => {
      const lo = location(item)[0] + (item === part ? 3 : 0);
      const range = actions.range(view,lo,lo + word[0].length);
      return range.compareBoundaryPoints(Range.START_TO_START,r) === 0;
    })) return;
    e.stopImmediatePropagation();
    show(part);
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
      if (CSS.highlights && outgoing.length) {
        const marks = new Highlight();
        for (const edge of outgoing.slice(0,1024)) marks.add(tagRange(edge));
        CSS.highlights.set("section-route",marks);
      }
    },
    get view() { return view; },
    get current() { return active; },
    get selected() { return active.selector; },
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
    reveal(item) {
      const [lo,hi] = location(item);
      if (lo >= view.root.lo && hi <= view.root.hi) return;
      show((regions.length && containing(item)) || entire);
    },
    rename(selector, hint) {
      const part = entries.get(selector);
      if (part) part.option.textContent = part.label + " · " + hint + " · " + countText(part.count) + " 行";
    }
  };
}
