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

function labelOf(body) {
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
  create: "创建合约", create2: "创建合约", selfdestruct: "SELFDESTRUCT",
  return: "返回", stop: "停止", loop: "循环", revert: "回滚"
};

// These are landmarks in the current text, not dynamic operation counts.
// Ignore quotes and whole identifiers which merely contain a keyword.
function landmarks(text, offset, helpers, visit) {
  const token = /"[^"\n]*"|\b(?:evm\.(call_into|staticcall_into|delegatecall_into|callcode_into|sstore|tstore|emit[0-4]|create2?|selfdestruct)\(|(return|stop|loop|revert)\b|(f\d+)\()/g;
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
    if (summary && name === "revert") summary = " · " + summary;
    visit(line, label + (summary || ""), byte, byte + hit[0].length, hit[3]);
    if (++items === 1024) break;
  }
  return items;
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
  const {layouts, functions: defs = [], reading, full} = model;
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
  if (!reading || (!defs.length && !arms.length)) return;
  toggle.hidden = false;
  toggle.onclick = () => {
    toggle.setAttribute("aria-expanded", String(panel.classList.toggle("revealed")));
  };

  const total = reading.lines(0, reading.root.hi).count;
  const parts = new Map(), helpers = new Map(), entries = new Map();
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
      const title = labelOf(reading.slice(body.readingStart, body.readingEnd));
      const part = {id, start:def.start, end:body.end + 2, readingStart:def.readingStart,
        readingEnd:body.readingEnd + 2, label:id + " · " + title, def};
      add(head, part);
      helpers.set(id, {part, label:title});
    }
  }

  const stack = [];
  const first = parts.get(restore) || (total >= 1000 && arms.length > 1 ? parts.get("arm-0") : entire);
  let active = first, view, metered, list = [];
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
  function visitCall(use) {
    const caller = [...entries.values()].find(p =>
      p.start <= use.start && p.end >= use.end) || parts.get("main") || entire;
    show(caller);
    mark(...location(use));
  }
  function fillJumps() {
    const label = option(jump, "", "操作定位");
    list = [];
    function link(parent, text, run) {
      option(parent, String(list.length), text);
      list.push(run);
    }
    if (active.def) {
      const first = group(jump, "回到调用点");
      for (const [i, use] of active.def.calls.entries()) {
        const parent = [...entries.values()].find(p => p.start <= use.start && p.end >= use.end);
        link(first, (i+1) + " · " + (parent?.selector || "主程序"), () => visitCall(use));
      }
      label.textContent = "调用位置 · " + list.length;
    } else {
      const original = metered ? full : reading;
      const [start,end] = location(active);
      const positions = group(jump, "按当前片段的行号定位");
      const n = landmarks(original.slice(start, end),start,helpers,(line,name,from,to,helper) =>
        link(positions, line + " 行 · " + name, () =>
          helper ? show(helpers.get(helper).part) : mark(from,to)));
      label.textContent = "操作定位 · " + (n === 1024 ? "前 1,024" : countText(n));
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
    message.textContent = active.selector ?
      (active.shared ? "共用分支节选，多个入口可能到达" : "入口分支节选，前后可能还有共用逻辑") :
      active.def ? "纯函数 · " + countText(active.def.calls.length) + " 个调用点" :
      defs.length ? "点击 f 编号查看纯函数" : "从菜单选择入口分支";
    panel.hidden = false;
    CSS.highlights?.delete("section-target");
    jump.replaceChildren();
    fillJumps();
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
    if (!helpers.size || !window.getSelection()?.isCollapsed) return;
    const pos = document.caretPositionFromPoint?.(e.clientX, e.clientY);
    const node = pos?.offsetNode;
    if (node?.nodeType !== Node.TEXT_NODE || !code.contains(node)) return;
    const word = [...node.data.matchAll(/\bf\d+(?=\()/g)].find(m =>
      m.index <= pos.offset && pos.offset <= m.index + m[0].length);
    const part = word && helpers.get(word[0])?.part;
    if (!part || part === active) return;
    const r = new Range();
    r.setStart(node,word.index);
    r.setEnd(node,word.index+word[0].length);
    const rect = r.getBoundingClientRect();
    if (e.clientX < rect.left || e.clientX > rect.right || e.clientY < rect.top || e.clientY > rect.bottom) return;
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
    paint() { syntax(code,code.textContent); },
    get view() { return view; },
    get current() { return active; },
    get selected() { return active.selector; },
    reveal(item) {
      const [lo,hi] = location(item);
      if (lo >= view.root.lo && hi <= view.root.hi) return;
      show(entire);
    },
    rename(selector, hint) {
      const part = entries.get(selector);
      if (part) part.option.textContent = part.label + " · " + hint + " · " + countText(part.count) + " 行";
    }
  };
}
