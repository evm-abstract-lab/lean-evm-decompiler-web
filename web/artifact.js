// A pinned artifact supplies every source location. The legacy reader's SSA
// labels, line numbers and symbol tooltips are never used as location hints.
const $ = id => document.getElementById(id);
const encoder = new TextEncoder();
const decoder = new TextDecoder("utf-8", {fatal: true});
const nat = n => Number.isSafeInteger(n) && n >= 0;
const hexBytes = s => typeof s === "string" && /^0x(?:[0-9a-f]{2})*$/.test(s);
const range = (a, b) => "[" + a + ", " + b + ")";
const perPage = 96;

function requireField(condition, message) {
  if (!condition) throw new Error(message);
}

function element(tag, className, text) {
  const e = document.createElement(tag);
  if (className) e.className = className;
  if (text !== undefined) e.textContent = text;
  return e;
}

function button(label, className, fn) {
  const b = element("button", className, label);
  b.type = "button";
  b.addEventListener("click", fn);
  return b;
}

function indexValue(map, key, value) {
  if (!map.has(key)) map.set(key, []);
  map.get(key).push(value);
}

const roles = {statement: "整句", resource: "资源", value: "值"};
const kinds = {
  operation: "直接操作", "gas-checkpoint": "资源检查点",
  immediate: "立即数", zero: "零值来源", "memory-writer": "内存写入",
  "memory-reader": "内存读取", "memory-copy": "内存复制",
  "computed-value": "值计算", "stack-copy": "栈复制",
  "stack-permutation": "栈重排", "memory-extent": "内存范围"
};
const reasonText = {
  "truncated PUSH immediate": "PUSH 的立即数不完整",
  "missing explicit terminal instruction": "缺少显式终止指令",
  "invalid or unavailable Osaka opcode": "该指令无效或不适用于 Osaka",
  "opcode outside certified fragment": "该指令尚未纳入正式文本证明范围",
  "instruction budget": "已达到证明生成的指令预算",
  "operand stack underflow": "操作数栈下溢",
  "EVM stack capacity exceeded": "超出 EVM 栈容量",
  "constant memory exceeds materialization limit": "常量内存超出构造上限"
};
function relation(kind) {
  if (kind === "operation") return "operation";
  if (kind === "gas-checkpoint") return "resource";
  return "data";
}

// The wire coordinates are half-open UTF-8 byte ranges. Decode slices only
// at validated character boundaries. DOM UTF-16 positions are never PCs.
function inspectArtifact(a, expected) {
  requireField(a?.versions?.schema === "evm-decompiler-artifact/1" &&
    a.versions.fork === "Osaka" && a.versions.profile === "unrestricted-message",
    "产物版本或执行上下文不兼容。");
  requireField(hexBytes(a.source) && a.source === expected.runtime && a.hir?.source === a.source &&
    /^0x[0-9a-f]{64}$/.test(a.sourceKeccak256) &&
    (!expected.codeHash || expected.codeHash === a.sourceKeccak256),
    "产物与所选字节码不一致，已停止关联。");
  const inputSize = (a.source.length - 2) / 2;
  const sites = a.disassembly, hir = a.hir.statements;
  requireField(Array.isArray(sites) && Array.isArray(hir) && hir.length === inputSize,
    "HIR 槽数与原始字节码长度不一致。");
  const pcIndex = new Map();
  let nextPC = 0;
  for (const [i, site] of sites.entries()) {
    requireField(site.pc === nextPC && nat(site.end) && site.end > site.pc && site.end <= inputSize &&
      typeof site.name === "string" && typeof hir[site.pc]?.action === "string" &&
      site.bytes === "0x" + a.source.slice(site.pc * 2 + 2, site.end * 2 + 2),
      "反汇编与原始字节区间不一致。");
    pcIndex.set(site.pc, i);
    nextPC = site.end;
  }
  requireField(nextPC === inputSize, "反汇编没有覆盖完整源字节。");
  const formal = a.formal;
  const model = {a, sites, hir, pcIndex, byPC: new Map(), byHIR: new Map(),
    occurrences: new Map(), statements: [], children: new Map()};
  if (formal?.status === "hir-only") {
    requireField(nat(formal.pc) && typeof formal.reason === "string" &&
      Array.isArray(a.mapping) && a.mapping.length === 0 && a.expressionText == null,
      "缺少正式生成诊断或来源状态冲突。");
    return model;
  }
  const cert = formal?.certificate;
  requireField(formal?.status === "certified" && typeof formal.text === "string" &&
    cert?.source === a.source && cert.fork === a.versions.fork && cert.profile === a.versions.profile &&
    cert.model === a.versions.model && Array.isArray(cert.rows) && Array.isArray(a.mapping),
    "正式文本或证书与当前产物不匹配。");
  const utf8 = encoder.encode(formal.text);
  const slice = (lo, hi) => decoder.decode(utf8.subarray(lo, hi));
  model.slice = slice;
  model.textLength = utf8.length;
  for (const loc of a.mapping) {
    requireField(typeof loc.id === "string" && !model.occurrences.has(loc.id) &&
      nat(loc.step) && loc.step < cert.rows.length && Object.hasOwn(roles, loc.role) &&
      nat(loc.start) && nat(loc.end) && loc.start < loc.end && loc.end <= utf8.length &&
      Array.isArray(loc.origins), "高级节点或打印位置无效。");
    slice(loc.start, loc.end);
    model.occurrences.set(loc.id, loc);
    if (loc.role === "statement") model.statements.push(loc);
    else indexValue(model.children, loc.step, loc);
    for (const o of loc.origins) {
      const site = sites[pcIndex.get(o.pc)];
      // The current HIR stores the executable instruction at the physical
      // opcode offset, even though PUSH immediate slots also have templates.
      requireField(site && o.hirIndex === site.pc &&
        nat(o.start) && nat(o.end) && o.start >= site.pc && o.start < o.end &&
        o.end <= site.end && typeof o.kind === "string", "来源引用或字节范围无效。");
      const edge = {loc, o};
      indexValue(model.byPC, o.pc, edge);
      indexValue(model.byHIR, o.hirIndex, edge);
    }
  }
  model.statements.sort((a, b) => a.start - b.start);
  const steps = new Set();
  let prev = 0;
  for (const row of model.statements) {
    requireField(prev <= row.start && !steps.has(row.step), "语句位置重叠。");
    steps.add(row.step);
    let cursor = row.start;
    for (const item of (model.children.get(row.step) ?? []).sort((x, y) => x.start - y.start)) {
      requireField(item.start >= cursor && item.end <= row.end, "子表达式超出所属语句。");
      cursor = item.end;
    }
    prev = row.end;
  }
  requireField([...model.children.keys()].every(step => steps.has(step)), "子表达式缺少语句。");
  // v2 replaces the terminal value expression. v1 UTF-8 offsets cannot be
  // reused inside it. Check the shared gas schedule and terminal identity,
  // then allow navigation only through the single v1 whole-value occurrence.
  if (a.expressionText != null) {
    const conflict = "计算表达式与正式文本的资源检查点或终结方式不一致。";
    requireField(typeof a.expressionText === "string", conflict);
    const rows = formal.text.split("\n");
    const expressions = a.expressionText.split("\n");
    const last = expressions.at(-1);
    const prefix = /^(?:return|revert) gas [0-9]+ /.exec(rows.at(-1))?.[0];
    requireField(expressions[0] === "evm-lang/2 osaka pure" && rows.length === expressions.length &&
      rows.slice(1, -1).every((s, i) => s === expressions[i + 1]) &&
      prefix && last.startsWith(prefix) && last.length > prefix.length, conflict);
    const values = (model.children.get(cert.rows.length - 1) ?? []).filter(v => v.role === "value");
    model.expression = {last, loc: values.length === 1 && values[0].precision === "conservative" ?
      values[0] : null};
  }
  return model;
}

function saveFile(name, mime, text) {
  const a = element("a");
  const url = URL.createObjectURL(new Blob([text], {type: mime}));
  a.download = name;
  a.href = url;
  document.body.append(a);
  a.click();
  a.remove();
  setTimeout(() => URL.revokeObjectURL(url), 1000);
}

// Keep the exact canonical JSON substring from the Lean envelope. Serializing
// parsed JSON here could silently round Nat fields above 2^53 - 1.
async function readEnvelope(response) {
  const raw = await response.text();
  const body = JSON.parse(raw);
  if (!response.ok) throw new Error(body.error?.message || "无法取得反编译产物。");
  const prefix = /^\{"analysisMs":\d+,"artifact":/.exec(raw);
  requireField(prefix && raw.endsWith("}") && nat(body.analysisMs), "传输格式不兼容。");
  return {artifact: body.artifact, analysisMs: body.analysisMs, wire: raw.slice(prefix[0].length, -1)};
}

function mountArtifact(model, wire, elapsed, expected) {
  const {a, sites, hir, byPC, byHIR, pcIndex, occurrences} = model;
  const formal = a.formal;
  const certified = formal.status === "certified";
  const formalPane = $("formal-code");
  const parentRows = $("physical-rows");
  let currentPage = 0, active = null;
  let marked = new Map();
  const selectedNodes = new Set();
  const nodeElements = new Map();
  const totalPages = Math.max(1, Math.ceil(sites.length / perPage));
  $("formal-status").textContent = certified ? "正式文本 · 生成器报告已认证" : "仅有 HIR · 未生成正式文本";
  $("formal-status").dataset.accepted = String(certified);
  $("mapping-status").textContent = !a.mapping.length ? "来源映射不可用" :
    "来源 · 可重放的静态映射，尚未独立复核";
  $("artifact-time").textContent = "产物生成 " + elapsed.toLocaleString() + " 毫秒";
  $("artifact-profile").textContent = a.versions.fork + " · 不限制入口 gas · " +
    hir.length.toLocaleString() + " 字节 · " + sites.length.toLocaleString() + " 条物理指令";
  $("artifact-input").textContent = expected.address ?
    expected.address + " @ " + expected.blockHash : "直接输入的运行时代码";
  $("artifact-hash").textContent = a.sourceKeccak256;
  $("artifact-bytes").textContent = a.source;
  $("artifact-versions").textContent = JSON.stringify(a.versions, null, 2);
  const fileBase = "evm-" + a.sourceKeccak256.slice(2, 14);
  $("download-json").onclick = () => saveFile(fileBase + ".json", "application/json", wire);
  $("download-text").disabled = !certified;
  $("download-text").onclick = certified ?
    () => saveFile(fileBase + ".evm", "text/plain;charset=utf-8", formal.text) : null;
  $("expression-panel").hidden = !model.expression;
  if (model.expression) {
    const {last, loc} = model.expression;
    const expression = $("expression-code");
    expression.textContent = last;
    expression.setAttribute("aria-pressed", "false");
    expression.disabled = !loc;
    expression.onclick = loc ? () => forward(loc) : null;
    $("expression-note").textContent = loc ?
      "仅展示末行。点击查看整个结果的保守来源，未细分到子表达式。" :
      "仅展示末行。整值来源不可用。";
    $("download-expression").onclick = () =>
      saveFile(fileBase + ".expr.evm", "text/plain;charset=utf-8", a.expressionText);
  }

  function placeOnPage(pc) {
    if (!pcIndex.has(pc)) return;
    currentPage = Math.floor(pcIndex.get(pc) / perPage);
  }

  function renderPhysical() {
    const first = currentPage * perPage;
    const fragment = document.createDocumentFragment();
    for (const site of sites.slice(first, first + perPage)) {
      const row = element("tr");
      row.dataset.pc = site.pc;
      const selected = marked.has(site.pc);
      if (selected) row.classList.add("linked");
      const pc = element("td");
      pc.append(button(String(site.pc), "pc-link", () => reverse(site, "pc")));
      const ir = element("td");
      const instruction = hir[site.pc];
      // Omit repeated namespace qualifiers in the table. The full action
      // remains available in the tooltip, evidence view and JSON download.
      const shortName = instruction.action.replaceAll("Decompiler.IR.", "")
        .replaceAll("EvmSemantics.Operation.", "");
      const slot = button(shortName, "hir-link", () => reverse(site, "hir"));
      slot.dataset.hirIndex = site.pc;
      slot.title = "HIR[" + site.pc + "] · " + instruction.action + "\n基础 gas " + instruction.baseGas +
        " · 需要 " + instruction.required + " · 产生 " + instruction.produced;
      ir.append(slot);
      const assembly = element("td");
      assembly.append(button(site.name, "asm-link", () => reverse(site, "pc")));
      const raw = element("td", "byte-run");
      for (let offset = site.pc; offset < site.end; offset++) {
        const byte = a.source.slice(2 + 2 * offset, 4 + 2 * offset);
        const target = button(byte, "byte-link", () => reverse(site, "byte", offset));
        target.dataset.byte = offset;
        target.title = "字节偏移 " + offset + (offset === site.pc ? " · 操作码" : " · 立即数");
        if (selected && (marked.get(site.pc) ?? []).some(o => offset >= o.start && offset < o.end))
          target.classList.add("source-byte");
        raw.append(target);
      }
      row.append(pc, ir, assembly, raw);
      fragment.append(row);
    }
    parentRows.replaceChildren(fragment);
    $("page-number").textContent = (currentPage + 1) + " / " + totalPages;
    $("prev-page").disabled = currentPage === 0;
    $("next-page").disabled = currentPage + 1 >= totalPages;
  }

  function reveal(pc) {
    placeOnPage(pc);
    renderPhysical();
    const row = parentRows.querySelector('[data-pc="' + pc + '"]');
    if (!row) return;
    const scroller = row.closest(".physical-scroll");
    scroller.scrollTop = Math.max(0, row.offsetTop - scroller.clientHeight / 3);
  }

  function select(ids) {
    if (model.expression?.loc)
      $("expression-code").setAttribute("aria-pressed", String(ids.has(model.expression.loc.id)));
    for (const e of selectedNodes) e.classList.remove("linked");
    selectedNodes.clear();
    for (const id of ids) {
      const e = nodeElements.get(id);
      if (e) {
        e.classList.add("linked");
        selectedNodes.add(e);
      }
    }
    const first = selectedNodes.values().next().value;
    if (first) {
      if ([...selectedNodes].some(e => e.closest(".charge-row"))) setGas(false);
      formalPane.scrollTop = Math.max(0, first.offsetTop - formalPane.clientHeight / 3);
    }
  }

  function currentEdges() {
    if (!active) return [];
    if (active.loc) return active.loc.origins.map(o => ({loc: active.loc, o}));
    const edges = active.mode === "hir" ? byHIR.get(active.site.pc) : byPC.get(active.site.pc);
    return (edges ?? []).filter(({o}) => active.mode !== "byte" ||
      (active.offset >= o.start && active.offset < o.end));
  }

  function showSelection() {
    const all = currentEdges();
    const filter = $("origin-filter").value;
    const edges = all.filter(({o}) => filter === "all" || relation(o.kind) === filter);
    const ids = new Set(edges.map(({loc}) => loc.id));
    if (active.loc) ids.add(active.loc.id);
    select(ids);
    marked = new Map();
    const links = $("origin-links"), reverseLinks = $("occurrence-links");
    links.replaceChildren();
    reverseLinks.replaceChildren();
    const evidence = new Set();
    const emitted = new Set();
    for (const {loc, o} of edges) {
      indexValue(marked, o.pc, o);
      evidence.add(o.hirIndex);
      const precision = o.precision ?? loc.precision;
      const label = (Object.hasOwn(kinds, o.kind) ? kinds[o.kind] : o.kind) +
        " · HIR[" + o.hirIndex + "] · PC " + o.pc + " · " + range(o.start, o.end) +
        (precision === "conservative" ? " · 保守关联" :
          precision === "unavailable" ? " · 值来源不可用" : "");
      if (emitted.has(label)) continue;
      emitted.add(label);
      links.append(button(label, "link-chip", () => reveal(o.pc)));
    }
    if (!active.loc) {
      const {site, mode, offset} = active;
      evidence.add(site.pc);
      if (!marked.has(site.pc)) marked.set(site.pc, mode === "byte" ?
        [{start: offset, end: offset + 1}] : [{start: site.pc, end: site.end}]);
      for (const id of ids) {
        const loc = occurrences.get(id);
        const label = roles[loc.role] + " · " + id + " · " + range(loc.start, loc.end);
        reverseLinks.append(button(label, "link-chip back-link", () => forward(loc)));
      }
    }
    const subject = active.loc ? roles[active.loc.role] + " " + active.loc.id :
      (active.mode === "byte" ? "字节 " + active.offset + " · " :
        active.mode === "hir" ? "HIR[" + active.site.pc + "] · " : "") + "PC " + active.site.pc;
    $("selection-info").textContent = subject + "　" + (edges.length ?
      marked.size + " 个指令位置 · " + ids.size + " 个高级节点 · 字节范围为左闭右开" :
      all.length ? "没有符合筛选条件的来源。" : "没有关联的高级位置。");
    const rows = formal.certificate?.rows ?? [];
    const selectedRows = new Set(edges.map(({loc}) => loc.step));
    if (active.loc) selectedRows.add(active.loc.step);
    $("evidence-data").textContent = JSON.stringify({
      hir: [...evidence].map(index => ({index, ...hir[index]})),
      certificate: [...selectedRows].map(step => ({step, ...rows[step]}))
    }, null, 2);
    const first = active.loc ? marked.keys().next().value : active.site.pc;
    reveal(first);
  }

  function forward(loc) {
    active = {loc};
    $("origin-filter").value = "all";
    showSelection();
  }

  function reverse(site, mode, offset) {
    active = {site, mode, offset};
    $("origin-filter").value = "all";
    showSelection();
  }

  function setGas(folded) {
    formalPane.classList.toggle("folded-gas", folded);
    $("toggle-gas").setAttribute("aria-pressed", String(folded));
    $("toggle-gas").textContent = folded ? "展开资源" : "折叠资源";
  }

  function occurrence(loc, tag = "span") {
    const item = element(tag, "occurrence role-" + loc.role);
    item.dataset.occurrence = loc.id;
    item.setAttribute("role", "button");
    item.tabIndex = 0;
    item.title = roles[loc.role] + " · " + loc.id;
    item.addEventListener("click", e => { e.stopPropagation(); forward(loc); });
    item.addEventListener("keydown", e => {
      if (e.key !== "Enter" && e.key !== " ") return;
      e.preventDefault();
      e.stopPropagation();
      forward(loc);
    });
    nodeElements.set(loc.id, item);
    return item;
  }

  function renderFormal() {
    formalPane.replaceChildren();
    $("formal-error").hidden = certified;
    formalPane.hidden = !certified;
    $("toggle-gas").hidden = !certified;
    if (!certified) {
      $("formal-error").textContent = "PC " + formal.pc + " · " +
        (Object.hasOwn(reasonText, formal.reason) ? reasonText[formal.reason] : formal.reason) +
        "。可在右侧检查真实 HIR、反汇编与物理字节。";
      return;
    }
    let previous = 0;
    for (const loc of model.statements) {
      const item = occurrence(loc);
      const wrapper = element("span", "formal-row");
      const rowText = model.slice(loc.start, loc.end);
      if (rowText.startsWith("charge ")) wrapper.classList.add("charge-row");
      let from = loc.start;
      for (const child of model.children.get(loc.step) ?? []) {
        const value = occurrence(child);
        value.textContent = model.slice(child.start, child.end);
        item.append(model.slice(from, child.start), value);
        from = child.end;
      }
      item.append(model.slice(from, loc.end));
      const gap = model.slice(previous, loc.start);
      // The first gap contains the document header. Keep it visible when
      // folding charge rows; hidden newlines still belong to canonical text.
      if (!previous && gap.endsWith("\n")) {
        formalPane.append(gap.slice(0, -1));
        wrapper.append("\n");
      } else wrapper.append(gap);
      wrapper.append(item);
      formalPane.append(wrapper);
      previous = loc.end;
    }
    formalPane.append(model.slice(previous, model.textLength));
    requireField(formalPane.textContent === formal.text, "打印位置与正式正文不一致。");
    $("toggle-gas").hidden = !formalPane.querySelector(".charge-row");
    setGas(true);
  }

  $("origin-filter").onchange = () => { if (active) showSelection(); };
  $("origin-filter").disabled = !a.mapping.length;
  $("toggle-gas").onclick = () => setGas(!formalPane.classList.contains("folded-gas"));
  $("prev-page").onclick = () => { if (currentPage > 0) { currentPage--; renderPhysical(); } };
  $("next-page").onclick = () => { if (currentPage + 1 < totalPages) { currentPage++; renderPhysical(); } };
  $("evidence").open = false;
  $("origin-filter").value = "all";
  $("origin-links").replaceChildren();
  $("occurrence-links").replaceChildren();
  $("evidence-data").textContent = "";
  $("selection-info").textContent = "点击高级语句、数值、HIR、反汇编或任意字节查看对应来源。";
  renderFormal();
  if (!certified && pcIndex.has(formal.pc)) reverse(sites[pcIndex.get(formal.pc)], "pc");
  else renderPhysical();
}

export function createExplorer(listing, showReader, suspendReader) {
  let controller = null;
  let sourceMode = false;
  const rawInput = $("raw-source");

  function reset() {
    controller?.abort();
    controller = null;
    $("artifact-result").hidden = true;
    $("artifact").hidden = true;
    $("artifact").setAttribute("aria-busy", "false");
    $("reading").hidden = sourceMode;
    $("artifact-progress").textContent = "";
    $("raw-error").hidden = true;
    for (const id of ["download-json", "download-text", "download-expression", "expression-code",
      "toggle-gas", "next-page", "prev-page"])
      $(id).onclick = null;
    $("origin-filter").onchange = null;
    for (const id of ["physical-rows", "formal-code", "expression-code", "origin-links", "occurrence-links", "evidence-data"])
      $(id).replaceChildren();
  }

  function switchMode(raw) {
    if (raw) suspendReader();
    sourceMode = raw;
    reset();
    $("lookup").hidden = raw;
    $("raw-lookup").hidden = !raw;
    $("mode-address").setAttribute("aria-pressed", String(!raw));
    $("mode-source").setAttribute("aria-pressed", String(raw));
    $("reading").hidden = raw;
  }

  function openAddress() { switchMode(false); }

  function forgetRawLink() {
    // A pasted contract belongs in the POST body. If the page was opened
    // through a sample link, avoid leaving its old bytes in the address bar.
    const url = new URL(location.href);
    if (!url.searchParams.has("source")) return;
    url.searchParams.delete("source");
    history.replaceState(null, "", url);
  }

  async function request(expected, url, opts) {
    reset();
    const current = new AbortController();
    controller = current;
    $("reading").hidden = true;
    $("artifact").hidden = false;
    $("back-to-reading").hidden = sourceMode;
    $("artifact-progress").textContent = "正在生成正式产物…";
    $("artifact").setAttribute("aria-busy", "true");
    try {
      const response = await fetch(url, {...opts, signal: current.signal});
      const envelope = await readEnvelope(response);
      if (controller !== current) return;
      const model = inspectArtifact(envelope.artifact, expected);
      $("artifact-result").hidden = false;
      mountArtifact(model, envelope.wire, envelope.analysisMs, expected);
      $("artifact-progress").textContent = "";
      $("artifact-title").focus({preventScroll: true});
    } catch (e) {
      if (controller !== current || current.signal.aborted) return;
      $("artifact-result").hidden = true;
      $("artifact-progress").textContent = e instanceof SyntaxError ?
        "服务响应格式错误，请检查请求或服务版本。" : e.message;
    } finally {
      if (controller === current) $("artifact").setAttribute("aria-busy", "false");
    }
  }

  function openRaw(raw) {
    switchMode(true);
    rawInput.value = raw;
    const hex = raw.trim().replace(/^0x/i, "").replace(/\s+/g, "").toLowerCase();
    if (!/^(?:[a-f\d]{2})+$/.test(hex) || hex.length > 98304) {
      $("raw-error").textContent = "请输入完整的十六进制字节，最多 49,152 字节。";
      $("raw-error").hidden = false;
      rawInput.focus();
      return;
    }
    const runtime = "0x" + hex;
    request({runtime}, "/api/artifact", {method: "POST", body: runtime,
      headers: {"Content-Type": "text/plain; charset=utf-8"}});
  }

  $("mode-source").onclick = () => { switchMode(true); rawInput.focus(); };
  $("mode-address").onclick = () => {
    openAddress();
    forgetRawLink();
    showReader();
  };
  $("back-to-reading").onclick = () => { reset(); $("inspect-address").focus(); };
  $("raw-lookup").onsubmit = e => { e.preventDefault(); openRaw(rawInput.value); };
  rawInput.oninput = () => { forgetRawLink(); reset(); };
  for (const item of document.querySelectorAll("[data-runtime]"))
    item.onclick = () => { forgetRawLink(); openRaw(item.dataset.runtime); };
  $("inspect-address").onclick = () => {
    const current = listing();
    if (!current) return;
    const query = new URLSearchParams({address: current.address, blockHash: current.blockHash});
    request({address: current.address, blockHash: current.blockHash, runtime: current.runtime,
      codeHash: current.listing.codeHash}, "/api/artifact?" + query, {});
  };
  return {reset, openAddress, openRaw};
}
