// A pinned artifact supplies every source location. The analysis views' SSA
// labels, line numbers and symbol tooltips are never used as location hints.
import {createTermHelp, revealText} from "./lang-help.js";
import {mountSections} from "./sections.js";

const $ = id => document.getElementById(id);
const encoder = new TextEncoder();
const decoder = new TextDecoder("utf-8", {fatal: true});
const nat = n => Number.isSafeInteger(n) && n >= 0;
const hexBytes = s => typeof s === "string" && /^0x(?:[0-9a-f]{2})*$/.test(s);
const range = (a, b) => "[" + a + ", " + b + ")";
const perPage = 96;
const fileHeader = profile => "evm-lang osaka message " + profile + "\n";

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
  const values = map.get(key);
  if (values) values.push(value);
  else map.set(key, [value]);
}

const roles = {statement: "整句", resource: "资源", value: "值"};
const kinds = {
  operation: "直接操作", "gas-checkpoint": "资源检查点",
  immediate: "立即数", zero: "零值来源", "memory-writer": "内存写入",
  "memory-reader": "内存读取", "memory-copy": "内存复制",
  "computed-value": "值计算", "stack-copy": "栈复制",
  "stack-permutation": "栈重排", "memory-extent": "内存范围", keccak: "Keccak 运算",
  "byte-writer": "字节写入"
};
const reasonText = {
  "operand stack underflow in effectful instruction": "带有可观察效果的指令缺少操作数",
  "structured search work limit": "结构化分析达到搜索上限",
  "structured instruction budget exhausted": "程序展开达到指令上限",
  "unresolved jump destination": "无法确定跳转目标",
  "candidate crosses an enclosing continuation": "多个控制流区域的出口重叠",
  "invalid or unavailable Osaka opcode": "该指令无效或不适用于 Osaka",
  "opcode outside certified fragment": "该指令尚未纳入正式文本证明范围",
  "instruction budget": "已达到证明生成的指令预算",
  "operand stack underflow": "操作数栈下溢",
  "EVM stack capacity exceeded": "超出 EVM 栈容量",
  "constant memory exceeds materialization limit": "常量内存超出构造上限",
  "source, round-trip or static validation failed": "源代码匹配、文本往返或静态检查未通过",
  "guard recognized, continuation proof incomplete": "已识别入口条件，后续分支的证明尚未完成"
};
function relation(kind) {
  if (kind === "operation") return "operation";
  if (kind === "gas-checkpoint") return "resource";
  return "data";
}

// Read directly from the validated source range. A PUSH can include leading
// zero bytes and its immediate may exceed JavaScript's safe integer range.
function pushes(site, value) {
  const width = site.end - site.pc - 1;
  return width >= 1 && width <= 32 &&
    Number.parseInt(site.bytes.slice(2, 4), 16) === 0x5f + width &&
    BigInt("0x" + site.bytes.slice(4)) === BigInt(value);
}

// A prefix diagnostic points to two physical continuations. Reject immediates,
// out-of-range targets and stale branch metadata before creating links.
function checkGuardDiagnostic(guard, sites, pcIndex) {
  const {limit, short, long, free, selectors} = guard;
  requireField(nat(limit) && limit <= 255 && hexBytes(free) &&
    free.length > 2 && free.length <= 66 && pcIndex.has(long) && pcIndex.has(short) &&
    sites[7]?.bytes === "0x57" && sites[7].end === long &&
    sites[pcIndex.get(short)].bytes === "0x5b" &&
    sites[1].bytes === "0x6040" && sites[2].bytes === "0x52" &&
    sites[3].bytes === "0x60" + limit.toString(16).padStart(2, "0") &&
    sites[4].bytes === "0x36" && sites[5].bytes === "0x10" &&
    pushes(sites[6], short) && pushes(sites[0], free),
    "入口条件或分支位置与源字节不一致。");

  // The current extractor has seven physical instructions before the
  // first comparison. Each comparison has five, with variable PUSH widths.
  // Track instruction indices, so repeated selectors retain bytecode order.
  if (selectors == null) return;
  const conflict = "选择器比较或跳转目标与源字节不一致。";
  requireField(Array.isArray(selectors) && selectors.length > 0, conflict);
  let i = pcIndex.get(long) + 7;
  for (const entry of selectors) {
    requireField(pcIndex.get(entry?.pc) === i && pcIndex.has(entry.target) &&
      hexBytes(entry.selector) && entry.selector.length === 10 &&
      sites[i].bytes === "0x80" && sites[i + 2]?.bytes === "0x14" && sites[i + 4]?.bytes === "0x57" &&
      sites[i + 1].bytes === "0x63" + entry.selector.slice(2) && pushes(sites[i + 3], entry.target) &&
      sites[pcIndex.get(entry.target)].bytes === "0x5b", conflict);
    i += 5;
  }
  requireField(sites[i]?.bytes === "0x5b", conflict);
}

// The wire coordinates are half-open UTF-8 byte ranges. Decode slices only
// at validated character boundaries. DOM UTF-16 positions are never PCs.
// The native producer numbers links by step and role. Use a compact
// table when the rows are dense and those names agree exactly. Older
// identifiers and sparse maps retain the same exact string lookup.
function indexOccurrences(links, count) {
  const invalid = "高级节点或打印位置无效。";
  const slot = role => role === "statement" ? 0 : role === "value" ? 1 : 2;
  if (count >= 1024 && count <= links.length * 2) {
    const table = new Uint32Array(count * 3);
    let i = 0;
    for (; i < links.length; i++) {
      const loc = links[i];
      if (loc.id !== loc.step + "." + loc.role) break;
      const pos = 3 * loc.step + slot(loc.role);
      requireField(!table[pos], invalid);
      table[pos] = i + 1;
    }
    if (i === links.length) return {
      get(id) {
        if (typeof id !== "string") return;
        const dot = id.indexOf(".");
        if (dot < 1) return;
        const pos = 3 * Number(id.slice(0, dot)) + slot(id.slice(dot + 1));
        const loc = links[table[pos] - 1];
        return loc?.id === id ? loc : undefined;
      }
    };
  }
  const map = new Map();
  for (const loc of links) map.set(loc.id, loc);
  requireField(map.size === links.length, invalid);
  return map;
}

// A by-value LOG keeps the original writer as a conservative link to
// its first argument. Display a concrete range only when both projections,
// the store opcode and the whole price of that very step agree.
function logWindows(model, body) {
  const {a, full, reading, occurrences} = model;
  if (!a.formal.reading.includes("evm.log")) return;
  const rows = a.formal.certificate.rows;
  const writers = new Map(), windows = new Map();
  for (const loc of body) {
    if (loc.role !== "value" || loc.precision !== "conservative" ||
        loc.origins.length !== 1 || loc.origins[0].kind !== "word-writer") continue;
    // Two candidates at one position make the association ambiguous.
    writers.set(loc.start, writers.has(loc.start) ? null : loc);
  }
  for (const event of body) {
    if (event.role !== "statement" || event.precision !== "direct") continue;
    const row = rows[event.step], topics = row.opcode - 0xa0;
    if (topics < 0 || topics > 4 || event.origins.length !== 1 ||
        event.origins[0].pc !== row.pc || event.origins[0].kind !== "operation") continue;
    const prefix = "evm.log" + topics + "(";
    const writer = writers.get(event.start + prefix.length);
    if (!writer || writer.step >= event.step || writer.readingStart !== event.readingStart + prefix.length ||
        writer.end >= event.end || writer.readingEnd >= event.readingEnd) continue;
    const store = rows[writer.step];
    const width = store.opcode === 0x52 ? 32 : store.opcode === 0x53 ? 1 : 0;
    if (!width || writer.origins[0].pc !== store.pc) continue;
    const pack = "pack_bytes<uint" + width * 8 + ">(";
    const suffix = topics ? ", " : ")";
    const matches = (view, start, end) => {
      if (view.slice(event[start], writer[start]) !== prefix ||
          view.slice(writer[end], writer[end] + suffix.length) !== suffix) return false;
      const value = view.slice(writer[start], writer[end]);
      if (!value.startsWith(pack) || !value.endsWith(")")) return false;
      let depth = 1;
      for (const token of value.slice(pack.length, -1).matchAll(/"[^"\n]*"|[()]/g)) {
        if (token[0] === "(") depth++;
        if (token[0] === ")" && --depth === 0) return false;
      }
      return depth === 1;
    };
    if (!matches(full, "start", "end") || !matches(reading, "readingStart", "readingEnd")) continue;
    const fee = occurrences.get(writer.step + ".resource");
    if (!fee || fee.role !== "resource" || fee.precision !== "direct" || fee.step !== writer.step ||
        fee.origins.length !== 1 || fee.origins[0].pc !== store.pc || fee.origins[0].kind !== "gas-checkpoint" ||
        fee.end > event.start || fee.readingStart !== event.readingStart || fee.readingEnd !== event.readingEnd) continue;
    const price = memoryCharge.exec(full.slice(fee.start, fee.end));
    if (!price || !/^(0|[1-9]\d*)$/.test(price[1]) || price[2] !== String(width) || price[3] !== "0") continue;
    const lo = BigInt(price[1]);
    const info = {event, writer, fee, topics, lo, hi:lo + BigInt(width), pc:row.pc, storePC:store.pc};
    windows.set(event.id, info);
    windows.set(fee.id, info);
    for (const use of reading.sharedSites.get(writer.id) ?? [writer]) {
      if (use.precision === "conservative" && use.start === writer.start && use.end === writer.end)
        windows.set(use.id, info);
    }
  }
  return windows;
}

// Unknown revisions can still show matching projections without term help.
// Reject obsolete conditional syntax even when both projections and every
// byte offset agree. The codec's quoted bytes never contain escape sequences.
function hasRetiredGuard(text) {
  if (!text.includes("unless")) return false;
  for (const [token] of text.matchAll(/"[^"\n]*"|\bunless\b/g)) {
    if (token === "unless") return true;
  }
  return false;
}

function inspectArtifact(a, expected) {
  requireField(a?.versions?.schema === "evm-decompiler-artifact" &&
    a.versions.producer === "lean-evm-decompiler" &&
    a.versions.fork === "Osaka" && a.versions.profile === expected.profile &&
    a.versions.entryGasLimitExclusive === (expected.profile === "evm64" ? "18446744073709551616" : null) &&
    a.versions.memoryEndLimitExclusive === (expected.profile === "evm64" ? "4398046511104" : null),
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
  const model = {a, sites, hir, pcIndex, byPC: new Map(),
    occurrences: new Map(), resources: [], choiceLinks: new Map()};
  if (formal?.status === "hir-only") {
    requireField((formal.pc === null || nat(formal.pc)) && typeof formal.reason === "string" &&
      Array.isArray(a.mapping) && a.mapping.length === 0 &&
      formal.text === undefined && formal.reading === undefined && formal.certificate === undefined,
      "缺少正式生成诊断或来源状态冲突。");
    if (formal.guard != null) checkGuardDiagnostic(formal.guard, sites, pcIndex);
    return model;
  }
  const cert = formal?.certificate;
  const header = fileHeader(expected.profile);
  requireField(formal?.status === "certified" && typeof formal.text === "string" &&
    typeof formal.reading === "string" && formal.reading.length > 0 &&
    cert?.source === a.source && cert.fork === a.versions.fork && cert.profile === a.versions.profile &&
    cert.model === a.versions.model && ["linear", "guard", "structured"].includes(cert.kind) &&
    Array.isArray(cert.rows) && Array.isArray(a.mapping),
    "正式文本或证书与当前产物不匹配。");
  requireField(!hasRetiredGuard(formal.text) && !hasRetiredGuard(formal.reading),
    "这份产物使用了旧版条件语法，请从原始字节码重新导出。");
  for (const row of cert.rows) {
    const site = sites[pcIndex.get(row.pc)];
    requireField(site && row.width === site.end - site.pc &&
      row.opcode === Number.parseInt(site.bytes.slice(2, 4), 16), "证书的指令位置与源字节不符。");
  }
  const body = [];
  let outOfOrder = false, prior = -1;
  for (const loc of a.mapping) {
    requireField(typeof loc.id === "string" &&
      nat(loc.step) && loc.step < cert.rows.length && Object.hasOwn(roles, loc.role) &&
      Array.isArray(loc.origins), "高级节点或打印位置无效。");
    if (loc.role === "resource") {
      if (loc.step < prior) outOfOrder = true;
      prior = loc.step;
      model.resources.push(loc);
    } else body.push(loc);
    for (const o of loc.origins) {
      const site = sites[pcIndex.get(o.pc)];
      // The current HIR stores the executable instruction at the physical
      // opcode offset, even though PUSH immediate slots also have templates.
      requireField(site && o.hirIndex === site.pc &&
        nat(o.start) && nat(o.end) && o.start >= site.pc && o.start < o.end &&
        o.end <= site.end && typeof o.kind === "string", "来源引用或字节范围无效。");
      indexValue(model.byPC, o.pc, {loc, o});
    }
  }
  const full = encoder.encode(formal.text);
  const visible = encoder.encode(formal.reading);
  model.occurrences = indexOccurrences(a.mapping, cert.rows.length);
  // Falling off the image has no physical STOP byte. A sequence of pushes
  // may have only resource links. A final value can also be unused.
  const last = cert.rows.at(-1);
  const implicitStop = cert.kind === "structured" && last?.pc + last?.width === inputSize &&
    /(?:^|\n)stop$/.test(formal.reading) &&
    a.mapping.some(loc => loc.step === cert.rows.length - 1);
  requireField(body.some(loc => loc.role === "statement") || implicitStop, "缺少高级语句位置。");
  let project, mainStart;
  if (cert.kind === "guard") {
    requireField(cert.rows[7]?.opcode === 0x57 && cert.rows[7].pc === sites[7]?.pc,
      "入口条件与证书行不一致。");
    project = checkMeteredProjection(formal, body, header, true, visible).project;
    checkPricePrefix(formal, model.resources, visible.length, 4);
  } else if (cert.kind === "structured") {
    const prefix = header + '@code(hex"' + a.source.slice(2) + '")\n';
    const metered = checkMeteredProjection(formal, body, prefix, false, visible);
    project = metered.project;
    metered.indexChecks = new Map();
    model.functions = functionsIn(formal, full, visible, prefix, metered);
    checkIndexSteps(metered.indexChecks, model, cert.rows);
    checkCopyWindows(model, full, visible, metered, body);
    const lastBody = model.functions.at(-1)?.body;
    mainStart = lastBody ? lastBody.end + 4 : prefix.length;
    guardExits(model.functions, cert.rows, body, model.occurrences);
    const inOrder = priceOrder(model.functions);
    const early = joinedGuards(model, body, full, visible, metered, mainStart);
    let replySamples = 0;
    // Follow each call in order, then the individual charges in its
    // declaration. Inlining can reverse the visible positions.
    if (outOfOrder) model.resources.sort((left, right) => left.step - right.step);
    let previous;
    for (const loc of model.resources) {
      const r = cert.rows[loc.step];
      const charge = metered.charges.get(loc.start);
      requireField(charge && loc.end === charge.end && structuredCharge(r, charge.fee) &&
        nat(loc.readingStart) && loc.readingStart === charge.readingStart &&
        (charge.readingEnd === undefined || loc.readingEnd === charge.readingEnd) &&
        nat(loc.readingEnd) && loc.readingStart < loc.readingEnd && loc.readingEnd <= visible.length &&
        (!previous || previous.step < loc.step) && (early.get(loc) ?? inOrder)(loc) &&
        loc.origins.length === 1 && loc.origins[0].pc === r.pc && loc.origins[0].kind === "gas-checkpoint",
        "资源检查点与证书行不一致。");
      if (charge.image) charge.step = loc.step;
      if (charge.storedShift) requireField(storedShift(model, cert.rows, loc.step, charge.storedShift),
        "移位写入、费用与来源位置不一致。");
      if (charge.sample !== undefined) {
        replySamples++;
        const value = model.occurrences.get(loc.step + ".value");
        requireField(r.opcode === 0x3d && value?.role === "value" && value.step === loc.step &&
          value.start === charge.sample && value.end === charge.sample + 2 &&
          value.origins.length === 1 && value.origins[0].pc === r.pc && value.origins[0].kind === "operation",
          "资源检查点与证书行不一致。");
      }
      if (charge.choice) {
        const {bit, yes, count} = charge.choice;
        const step = loc.step - count;
        const test = model.occurrences.get(step + ".statement");
        const jump = model.occurrences.get(step + ".resource");
        requireField(test && jump && cert.rows[step]?.opcode === 0x57 &&
          jump.readingStart === loc.readingStart, "条件费用与原先的跳转不一致。");
        model.choiceLinks.set(loc.id, {test, bit, yes, cost:r.gas});
      }
      previous = loc;
    }
    checkImagePrices(model, cert.rows, visible, metered.imageFees);
    checkImageWrites(metered.updates, body, cert, model, metered.imageExits);
    const replyCalls = model.functions.reduce((n, d) => d.replyBuffer ? n + d.calls.length : n, 0);
    requireField(replySamples === 3 * replyCalls, "资源检查点与证书行不一致。");
  } else {
    const shift = checkPricePrefix(formal, model.resources, visible.length, cert.rows.length);
    project = position => position - shift;
    requireField(formal.text.slice(shift) === formal.reading, "高级语言正文与正式文本不一致。");
    requireField(body.every(loc =>
      loc.start === shift + loc.readingStart && loc.end === shift + loc.readingEnd),
      "正式文本与阅读位置不一致。");
  }
  model.full = projection(full, a.mapping, "start", "end");
  model.reading = projection(visible, body, "readingStart", "readingEnd");
  model.logWindows = logWindows(model, body);
  model.layouts = inferredLayouts(model, project);
  model.regions = regionsIn(model, project);
  if (model.regions.length) model.intro = dispatchIntro(model, mainStart, project);
  return model;
}

// A shared dispatcher starts with an initializer. Its transfers may
// lead to several labels, and the initializer itself can revert. Keep
// that code in view instead of guessing a destination from label order.
function dispatchIntro({regions, full, reading}, start, project) {
  const limit = regions[0].body.start;
  if (!nat(start) || start >= limit) return;
  const before = full.slice(start, limit);
  // Only a top-level loop starts at the left margin. The canonical
  // codec escapes newlines inside literals.
  const at = before.lastIndexOf("\nloop -> never {\n");
  if (at <= 0 || before[at - 1] !== ";") return;
  const end = start + encoder.encode(before.slice(0, at)).length;
  const readingStart = project(start), readingEnd = project(end);
  if (!nat(readingStart) || !nat(readingEnd) || readingStart >= readingEnd ||
      readingEnd + 8 > regions[0].body.readingStart ||
      reading.slice(readingEnd, readingEnd + 8) !== "\nloop {\n") return;
  const incoming = regions.some(r => r.jumps.some(j => start <= j.start && j.end <= end &&
    readingStart <= j.readingStart && j.readingEnd <= readingEnd));
  if (incoming) return {start, end, readingStart, readingEnd};
}

// Separate a physical entry from its incoming label. The same byte
// offset can have several checked entry layouts in the dispatch loop.
function regionsIn({a, full, reading, occurrences, functions, resources}, project) {
  const cert = a.formal.certificate, regions = cert.regions;
  if (regions === undefined) return [];
  const conflict = "共享分支的标签、跳转或目标位置与正文不一致。";
  const inside = (view, lo, hi) => nat(lo) && nat(hi) && lo < hi && hi <= view.root.hi &&
    view.boundary(lo) && view.boundary(hi);
  const pair = p => p && inside(full, p.start, p.end) && inside(reading, p.readingStart, p.readingEnd) &&
    project(p.start) === p.readingStart && project(p.end) === p.readingEnd;
  requireField(cert.kind === "structured" && Array.isArray(regions) && regions.length <= cert.rows.length, conflict);
  const seen = new Set();
  // The codec spells a long register list out when it exceeds the
  // abbreviation limit. Verify each number before trusting its width.
  const bank = /^mut \((x0(?:\.\.x(\d+)|(?:, x\d+)+))\) = /m.exec(a.formal.reading);
  let width = 0;
  if (bank?.[2]) width = Number(bank[2]);
  else if (bank) {
    const names = bank[1].split(", ");
    requireField(names.length <= 1025 && names.every((name, i) => name === "x" + i), conflict);
    width = names.length - 1;
  }
  function preserves(r) {
    if (r.preserved === undefined) return true;
    if (!nat(r.preserved) || !r.preserved || r.preserved > width || width > 1024) return false;
    const body = reading.slice(r.body.readingStart, r.body.readingEnd);
    // A tag-only arm can omit the entire tuple. Otherwise its first
    // destination must immediately follow the unchanged part. Ignore
    // nested loop variables outside this register bank.
    const direct = body.startsWith("x0 = ");
    let first = width + 1;
    for (const m of body.matchAll(/^ *(?:set )?x(\d+)(?:\.\.x\d+)? = /gm)) {
      const n = Number(m[1]);
      if (n > 0) first = Math.min(first, n);
    }
    return direct ? first > width :
      first === r.preserved + 1 && body.endsWith("x0 = x" + (width + 1));
  }
  // Routes.menu? sorts the retained labels. Sharing or inlining a body
  // can leave gaps. Match the actual entry statement and both spans.
  // Earlier packets serialized a transfer once per use of an
  // outlined helper. A repeated location is valid only if every
  // occurrence has a separate JUMP payment at that exact arm.
  function counted(site, jumps) {
    const helper = functions.find(f => f.body.start <= site.start && site.end <= f.body.end);
    if (!helper || jumps !== helper.calls.length) return false;
    return resources.filter(p => p.end + 2 === site.start &&
      p.readingStart === site.readingStart && p.readingEnd === site.readingEnd &&
      cert.rows[p.step].opcode === 0x56 && full.slice(p.start, site.start) === "8) ").length === jumps;
  }
  let previous = 0, previousTag = -1;
  const output = [];
  for (const r of regions) {
    const row = cert.rows[r?.step], p = r?.body;
    const entry = occurrences.get(r?.step + ".statement");
    requireField(row?.opcode === 0x5b && nat(r.step) && r.pc === row.pc && nat(r.tag) &&
      r.tag > previousTag && pair(p) && p.start >= previous &&
      entry?.role === "statement" && entry.step === r.step &&
      entry.origins.length === 1 && entry.origins[0].kind === "loop-entry" && entry.origins[0].pc === r.pc &&
      entry.start === p.start && entry.end === p.end &&
      entry.readingStart === p.readingStart && entry.readingEnd === p.readingEnd &&
      Array.isArray(r.jumps) && preserves(r), conflict);
    previousTag = r.tag;
    previous = p.end;
    const incoming = new Map();
    for (const jump of r.jumps) {
      requireField(pair(jump), conflict);
      const old = incoming.get(jump.start);
      if (old) {
        const p = old.site;
        requireField(p.end === jump.end && p.readingStart === jump.readingStart &&
          p.readingEnd === jump.readingEnd, conflict);
        old.count++;
        continue;
      }
      requireField(!seen.has(jump.start), conflict);
      incoming.set(jump.start, {site:jump, count:1});
      const prefix = reading.slice(jump.readingStart, Math.min(jump.readingStart + 24, jump.readingEnd));
      const match = /^\(?(\d+)(?:, |$)/.exec(prefix);
      requireField(match && match[1] === String(r.tag), conflict);
      seen.add(jump.start);
    }
    if (incoming.size === r.jumps.length) output.push(r);
    else {
      const jumps = [];
      for (const {site, count} of incoming.values()) {
        requireField(count === 1 || counted(site, count), conflict);
        jumps.push(site);
      }
      output.push({...r, jumps});
    }
  }
  return output;
}

// Match the whole declaration body emitted by Outline.WordLoop. The
// source and destination may overlap. The loop reads the current image
// on each iteration. A fused helper binds all four loop results
// before running a separately charged suffix.
const wordCopy = (source, target) => `mut (x4, x5, x6, x11) = (x1, x2, x3, x0);
  loop -> (uint256, uint256, uint256, bytes) {
    let (x7..x9) = if (x6 < 32) {
      break (x4, x5, x6, x11)
    } else {
      let x10 = unpack_bytes<uint256>(slice_zero_padded(x11, x4, 32));
      x11 = overlay(x11, x5, pack_bytes<uint256>(x10));
      ((${source}), (${target}), (x6 - 32))
    };
    set x4..x6 = x7..x9;
    continue
  }`;

// Each cursor can be either operand of its own addition. Enumerate
// just the four emitted forms. The stride and remaining length are fixed.
const wordCopies = ["32 + x4", "x4 + 32"].flatMap(a =>
  ["32 + x5", "x5 + 32"].map(b => wordCopy(a, b)));
const copyPrefixes = wordCopies.map(copy =>
  "let (x12..x15) = {\n    " + copy.replaceAll("\n", "\n  ") + "\n  };\n  ");

// The direct form keeps all four registers in scope for the suffix.
// Match both cursor orders, the current byte operand and the full step.
const directCopies = ["32 + x4", "x4 + 32"].flatMap(a =>
  ["32 + x5", "x5 + 32"].map(b =>
    "mut (x4, x5, x6, x11) = (x1, x2, x3, x0);\n  while (x6 >= 32) {\n" +
    "    let x10 = unpack_bytes<uint256>(slice_zero_padded(x11, x4, 32));\n" +
    "    x11 = overlay(x11, x5, pack_bytes<uint256>(x10));\n" +
    "    x4 = (" + a + ");\n    x5 = (" + b + ");\n    x6 = (x6 - 32)\n  };\n  "));

function directCopyPrices(prefix, text, def, metered) {
  const raw = text.split("\n", 8), visible = prefix.split("\n");
  if (raw.length !== 8 || raw[0] !== visible[0] ||
      raw.slice(5).join("\n") !== visible.slice(5, 8).join("\n")) return false;
  const {parse, expect, loop} = loopMeters(raw, def, metered);
  const test = parse(raw[1], "  while ", " {", 12);
  const read = parse(raw[2], "    let x10 = ", ";", 12);
  const write = parse(raw[3], "    ", ";", 12);
  const move = parse(raw[4], "    ", ";", 12);
  if (test.prices[0]?.fee !== "1" || test.prices.at(-1)?.fee !== "10" ||
      read.prices.at(-1)?.fee !== "memory(3, x4, 32, 0)" ||
      write.prices.at(-1)?.fee !== "memory(3, x5, 32, 0)" ||
      move.prices.at(-1)?.fee !== "8") return false;
  expect({start:loop, end:def.body.start + raw.join("\n").length - 1}, 0x5b, "statement");
  expect(test, 0x57, "statement");
  expect(read, 0x51, "value");
  expect(write, 0x52, "statement");
  const edge = expect(move, 0x56, "resource");
  // There are no fees between these three assignments.
  const shift = move.start - prefix.indexOf("x4 = (");
  const values = ["x4", "x5", "x6"].map(name => {
    const at = prefix.indexOf(name + " = (") + 5, past = prefix.indexOf(")", at) + 1;
    return {start:shift + at, end:shift + past,
      readingStart:def.body.readingStart + at, readingEnd:def.body.readingStart + past};
  });
  edge.updates = {test:test.prices.length, read:read.prices.length,
    write:write.prices.length, move:move.prices.length, values};
  return true;
}

// WordEntry.operand also admits constants and a constant offset
// added to one live register. Accept only those extra forms here.
function copyOperand(arg) {
  if (/^x(?:0|[1-9]\d*)$/.test(arg)) return true;
  const offset = /^\((\w+) \+ x(?:0|[1-9]\d*)\)$/.exec(arg) ||
    /^\(x(?:0|[1-9]\d*) \+ (\w+)\)$/.exec(arg);
  const value = offset ? offset[1] : arg;
  return /^0x[1-9a-f][0-9a-f]{4,63}$/.test(value) ||
    (/^(?:0|[1-9]\d{0,4})$/.test(value) && Number(value) < 65536);
}

// WordLoop.seedNames only binds a caller's bare variables. When both
// destination and size are literals, x2 and x3 cannot occur after the
// loop except in the recovered end pointer of a shared copy window.
// Leave ordinary suffixes (including dynamic-only ones) on their old path.
function checkCopyWindows(model, full, visible, {project, charges}, body) {
  const conflict = "复制结果、游标或费用与证书不一致。";
  const rows = model.a.formal.certificate.rows, checks = new Map(), sums = new Map();
  for (const def of model.functions) {
    if (!def.copySuffix || def.copyImage || !def.calls.some(use =>
      /, (?:0x[\da-f]+|\d+), (?:0x[\da-f]+|\d+)\)$/.test(
        decoder.decode(visible.subarray(use.readingStart, use.readingEnd))))) continue;
    const b = def.body;
    const code = decoder.decode(visible.subarray(b.readingStart, b.readingEnd));
    const suffix = code.slice((def.directCopy || copyPrefixes.find(p => code.startsWith(p))).length);
    if (!/\bx[23]\b/.test(suffix.replace(/"[^"\n]*"/g, ""))) continue;
    const tuple = /\n  \(x([1-9]\d*), x([1-9]\d*), x([1-9]\d*)\)$/.exec(suffix);
    requireField(def.calls.length >= 3 && def.header.endsWith(" -> (uint256, uint256, bytes) {") && tuple, conflict);
    const [base, size, image] = tuple.slice(1).map(Number);
    const load = "unpack_bytes<uint256>(slice_zero_padded(x" + image + ", 64, 32))";
    const length = "((x3 + x2) - x" + base + ")";
    requireField(nat(size) && size === base + 1 && base > image && image >= (def.directCopy ? 12 : 16) &&
      suffix.includes("let x" + image + " = ") &&
      suffix.endsWith("let x" + base + " = " + load + ";\n  let x" + size + " = " + length + ";" + tuple[0]), conflict);
    const priced = decoder.decode(full.subarray(b.start, b.end));
    const expect = (expression, opcode, fee, last = false) => {
      const index = last ? priced.lastIndexOf(expression) : priced.indexOf(expression);
      const read = last ? code.lastIndexOf(expression) : code.indexOf(expression);
      requireField(index >= 0 && read >= 0, conflict);
      const start = b.start + encoder.encode(priced.slice(0, index)).length;
      const readingStart = b.readingStart + encoder.encode(code.slice(0, read)).length;
      const end = start + expression.length, readingEnd = readingStart + expression.length;
      const price = charges.get(start - 2 - fee.length);
      requireField(project(start) === readingStart && project(end) === readingEnd && !checks.has(start) &&
        price?.fee === fee && price.end === start - 2 && price.readingStart === readingStart, conflict);
      const item = {start, end, readingStart, readingEnd, opcode, fee, prior:[], count:def.calls.length};
      checks.set(start, item);
      return item;
    };
    // Direct loops have already registered these exact steps and prices.
    if (!def.directCopy) {
      expect("unpack_bytes<uint256>(slice_zero_padded(x11, x4, 32))", 0x51, "memory(3, x4, 32, 0)");
      expect("x11 = overlay(x11, x5, pack_bytes<uint256>(x10))", 0x52, "memory(3, x5, 32, 0)");
    }
    expect(load, 0x51, "memory(3, 64, 32, 0)", true);
    const sub = expect(length, 0x03, "3", true);
    // A pushed constant can equal the end pointer without an ADD step.
    // If an ADD is present, only its exact subexpression belongs to it.
    for (let at = sub.start + 1; at < sub.end; at++) sums.set(at, sub);
    for (const use of def.calls) {
      const lhs = decoder.decode(visible.subarray(visible.lastIndexOf(10, use.readingStart - 1) + 1, use.readingStart));
      requireField(imageResult(def.header, lhs, conflict) &&
        lhs === decoder.decode(full.subarray(full.lastIndexOf(10, use.start - 1) + 1, use.start)), conflict);
    }
    def.copyWindow = true;
  }
  if (!checks.size) return;
  // The terminal charge belongs to the operation. Every earlier token
  // in its meter, even across price groups, must keep its own link at
  // this occurrence and cover exactly the same reading expression.
  const projected = new Map();
  for (const item of checks.values()) projected.set(item.readingStart, item);
  for (const [start, price] of charges) {
    const item = projected.get(price.readingStart);
    if (item && price.end < item.start - 2) item.prior.push(start);
  }
  for (const loc of body) {
    const item = checks.get(loc.start), sum = sums.get(loc.start);
    if (!item && !sum) continue;
    const row = rows[loc.step];
    const actual = model.occurrences.get(loc.step + "." + loc.role) === loc &&
      loc.origins.some(o => o.kind === "operation" && o.pc === row.pc);
    if (item) {
      requireField(item.count > 0 && loc.end === item.end && loc.readingStart === item.readingStart &&
        loc.readingEnd === item.readingEnd && loc.role === (item.opcode === 0x52 ? "statement" : "value") &&
        actual && row.opcode === item.opcode && row.width === 1 && row.gas === 3 &&
        structuredCharge(row, item.fee), conflict);
      for (const [i, start] of item.prior.entries()) {
        const step = loc.step - item.prior.length + i;
        const price = model.occurrences.get(step + ".resource");
        requireField(price?.step === step && price.start === start && price.readingEnd === item.readingEnd, conflict);
      }
      item.count--;
    } else if (row.opcode === 0x01) {
      const width = "(x3 + x2)".length;
      requireField(actual && row.gas === 3 && loc.role === "value" && loc.start === sum.start + 1 &&
        loc.end === loc.start + width && loc.readingStart === sum.readingStart + 1 &&
        loc.readingEnd === loc.readingStart + width, conflict);
    }
  }
  for (const item of checks.values()) requireField(!item.count, conflict);
}

// ReplyBuffer.body has two encodings. The older one binds each repeated
// size. The other passes x0 to the two writes and the strict slice, keeping
// each former read's payments *before* the next operation's own meter.
function replySentinel(body, priced, start, {project, charges}) {
  const empty = /^if \(x0 == 0\) \{\n    \(x0, (0|[1-9]\d{0,4}|0x[1-9a-f][0-9a-f]{4,63}), x1\)/.exec(body);
  if (!empty || (!empty[1].startsWith("0x") && Number(empty[1]) >= 65536)) return null;
  const stored = body.includes("let x8 = x0;");
  const names = stored ? ["@inline x4", "@inline x6", "let x8"] : ["@inline x5", "let x7", "@inline x9"];
  const width = stored ? "x8" : "x0";
  const samples = [];
  // Normalize only variable fixed-price prefixes. The full body below
  // determines the reading as compactProjection already checked every use.
  const form = priced.replace(/((?:@inline|let) x\d+) = @gas\(((?:\d+, )*\d+)\) /g,
    (attr, name, fees, index) => {
      if (name !== names[samples.length]) return attr;
      samples.push({fees, at:index + attr.indexOf("(") + 1});
      return name + " = ";
    })
    .replace(/@gas\((?:\d+, )*(memory\([^)]+\))\) /g, "@gas($1) ")
    .replace(/@gas\(\d+(?:, \d+)*\) (?=if |\(x0, |\(x3 \+ 32\);)/g, "");
  if (samples.length !== 3 || !/^(?:\d+, )*2$/.test(samples[0].fees) ||
      samples[1].fees !== "2" || samples[2].fees !== "2") return null;
  const stores = stored ? `@inline x4 = x0;
    let x5 = @gas(memory(3, 64, 32, 0)) overlay(x1, 64, pack_bytes<uint256>((x3 + abi.dynamic_size(@use(x4)))));
    @inline x6 = x0;
    let x7 = @gas(memory(3, x3, 32, 0)) overlay(x5, x3, pack_bytes<uint256>(@use(x6)));
    let x8 = x0;` : `@inline x5 = @gas(memory(3, 64, 32, 0)) overlay(x1, 64, pack_bytes<uint256>((x3 + abi.dynamic_size(x0))));
    let x7 = @gas(memory(3, x3, 32, 0)) overlay(@use(x5), x3, pack_bytes<uint256>(x0));`;
  if (form !== `if (x0 == 0) {
    (x0, ${empty[1]}, x1)
  } else {
    let x3 = @gas(memory(3, 64, 32, 0)) unpack_bytes<uint256>(slice_zero_padded(x1, 64, 32));
    ${stores}
    @inline x9 = (x3 + 32);
    let x10 = @gas(reply_range(3, x9, 0, ${width}, 3)) overlay(x7, @use(x9), slice(x2, 0, ${width}));
    (x0, x3, x10)
  }`) return null;
  // Each outer meter belongs to the original sample's x0, including
  // the prefix before the first sample. Resolve the third one to the
  // length in slice, after the destination and the dynamic copy price.
  const uses = ["abi.dynamic_size(x0)", "pack_bytes<uint256>(x0)", "slice(x2, 0, x0)"];
  for (const [i, {fees, at}] of samples.entries()) {
    const arg = stored ? "x0;" : uses[i];
    const operand = priced.indexOf(arg, at);
    if (operand < 0) return null;
    const use = start + operand + arg.indexOf("x0");
    const reading = project(use);
    if (reading == null || project(use + 2) !== reading + 2) return null;
    for (const price of fees.matchAll(/\d+/g)) {
      const charge = charges.get(start + at + price.index);
      if (!charge) return null;
      charge.readingStart = reading;
      charge.readingEnd = reading + 2;
      if (price.index + price[0].length === fees.length) charge.sample = use;
    }
  }
  return empty[1];
}

// Parse each meter once and bind the checked operation and all
// preceding prices to the same occurrence in both projections.
function loopMeters(raw, def, {charges, project, indexChecks}) {
  const conflict = "函数声明、调用位置与正文不一致。";
  const position = def.body;
  let offset = position.start + raw[0].length + 1;
  // Consume the same individual price tokens used for projection. A
  // parenthesized memory charge cannot end an outer list by itself.
  const parse = (line, prefix, suffix, high) => {
    requireField(line.startsWith(prefix) && line.endsWith(suffix), conflict);
    const prices = [];
    let i = prefix.length;
    while (line.startsWith("@gas(", i)) {
      i += 5;
      for (;;) {
        const entry = charges.get(offset + i);
        requireField(entry && entry.end > offset + i, conflict);
        prices.push({start:offset + i, end:entry.end, fee:entry.fee});
        i = entry.end - offset;
        const sep = line.slice(i, i + 2);
        requireField(sep === ", " || sep === ") ", conflict);
        i += 2;
        if (sep === ") ") break;
      }
    }
    const value = line.slice(i, -suffix.length);
    const plain = value.replace(/"[^"\n]*"/g, "");
    requireField(plain && !/[;{}]|\b(?:x0|buffer|continue|break)\b/.test(plain) &&
      [...plain.matchAll(/\bx(\d+)\b/g)].every(([,id]) => id[0] !== "0" && Number(id) < high), conflict);
    const start = offset + i, end = start + encoder.encode(value).length;
    offset += encoder.encode(line).length + 1;
    return {start, end, prices, value};
  };
  const expect = (expression, opcode, role) => {
    const {start, end, prices = []} = expression;
    const readingStart = project(start), readingEnd = project(end);
    const anchor = role === "resource" ? prices.at(-1) : expression;
    // Entry pays at JUMPDEST. The test's last price belongs to JUMPI.
    // On the back edge the JUMP itself has a resource location.
    const prior = prices.slice(opcode === 0x57 ? 1 : 0, -1);
    requireField(nat(readingStart) && nat(readingEnd) && readingStart < readingEnd &&
      !indexChecks.has(anchor.start), conflict);
    const check = {end:anchor.end, opcode, role, prior, readingStart, readingEnd,
      entry:loop, count:def.calls.length};
    indexChecks.set(anchor.start, check);
    return check;
  };
  const loop = offset + 2;
  return {parse, expect, loop};
}

// The while form has no break tuple. The body produces private,
// consecutive bindings, then updates the counter and the image in that
// order. Only the outer registers are visible after the loop.
function indexedWhile(code, priced, k, imageOnly, def, metered) {
  const list = code.split("\n"), raw = priced.split("\n");
  const word = "x" + k, image = "x" + (k + 1);
  const result = "  " + (imageOnly ? image : "(" + word + ", " + image + ")");
  const final = /^    (x\d+) = (x\d+)$/.exec(list.at(-3));
  if (raw.length < 7 || raw.length > 22 || list.length < 7 || raw[0] !== list[0] ||
      final?.[1] !== image || list.at(-2) !== "  };" || list.at(-1) !== result ||
      raw.slice(-3).join("\n") !== list.slice(-3).join("\n")) return false;
  const position = def.body;
  const {parse, expect, loop} = loopMeters(raw, def, metered);
  const test = parse(raw[1], "  while ", " {", k + 2);
  if (list[1] !== "  while " + test.value + " {" ||
      test.prices[0]?.fee !== "1" || test.prices.at(-1).fee !== "10") return false;
  expect(test, 0x57, "statement");
  const images = new Set([image]);
  let next = k + 2, output = false;
  for (const line of raw.slice(2, -4)) {
    const name = "x" + next;
    const label = line.startsWith("    @inline ") ? "@inline " : "let ";
    const rhs = parse(line, "    " + label + name + " = ", ";", next++);
    if (images.has(rhs.value) || /^(?:overlay|with_byte|slice|slice_zero_padded|bytes\.zeros|evm\.keccak256|abi\.error_(?:copy|words)_window)\(/.test(rhs.value) ||
        /^(?:abi\.packed_(?:store|window)|pack_bytes)</.test(rhs.value) ||
        /^(?:hex|ascii)"/.test(rhs.value) || (rhs.value.startsWith("(") && rhs.value.includes(" ++ ")))
      images.add(name);
    if (name === final[2]) output = label === "let " && images.has(name);
    // When a word access has a direct offset or one hidden in @use,
    // its memory charge must name that same operand, including the width.
    const load = /^unpack_bytes<uint256>\(slice_zero_padded\((x\d+), (?:@use\((x\d+)\)|(\w+)), 32\)\)$/.exec(rhs.value);
    const store = /^overlay\((x\d+), (?:@use\((x\d+)\)|(\w+)), pack_bytes<uint(8|256)>\(/.exec(rhs.value);
    const access = load || store;
    if (access) {
      if (!images.has(access[1])) return false;
      const addr = imageDecimal(access[2] ?? access[3]), byte = store?.[4] === "8";
      if (rhs.prices.at(-1)?.fee !== "memory(3, " + addr + ", " + (byte ? 1 : 32) + ", 0)") return false;
      expect(rhs, load ? 0x51 : byte ? 0x53 : 0x52, load ? "value" : "statement");
    }
  }
  const step = parse(raw.at(-4), "    " + word + " = ", ";", next);
  if (!output || !list.at(-4).startsWith("    " + word + " = ") || !list.at(-4).endsWith(";") ||
      step.prices.at(-1)?.fee !== "8") return false;
  expect({start:loop, end:position.end - result.length - 2}, 0x5b, "statement");
  expect(step, 0x56, "resource");
  return true;
}

// Stop at a known loop entry to obtain the incoming slot, encoded as
// -1 - slot. Callers without an entry only receive instruction indices.
function stackProducer(rows, hir, check, predecessor, entry) {
  // Follow a single stack slot. DUP and SWAP are permutations, and
  // unrelated operands may be skipped using the verified arities.
  return function producer(step, slot, budget = {left:192}, previous = predecessor) {
    // Nested returns share the same fuel. Every recursive step moves
    // strictly backwards, even on an untrusted certificate.
    while (step > 0 && budget.left-- > 0) {
      const i = previous(step, budget, slot);
      if (i === null) return;
      if (i === entry) return -1 - slot;
      const row = rows[i], op = row.opcode;
      if (op >= 0x80 && op <= 0x8f) {
        slot = slot ? slot - 1 : op - 0x80;
      } else if (op >= 0x90 && op <= 0x9f) {
        if (!slot || slot === op - 0x8f) slot = op - 0x8f - slot;
      } else {
        const {required, produced} = hir[row.pc];
        check(nat(required) && nat(produced) && required <= 1024 && produced <= 1024);
        if (slot < produced) return i;
        slot += required - produced;
      }
      step = i;
    }
  };
}

// Match the three RHS locations to the values actually carried over
// the back edge. Do not assume an order for the ADDs. The decrement
// can be either SUB or an ADD with a negative immediate.
function checkCopyUpdates(model, rows, jump, {read, write, move, test, values}, conflict) {
  const store = jump - move, load = store - write, guard = load - read, entry = guard - test + 1;
  if (rows[entry]?.opcode !== 0x5b || rows[guard]?.opcode !== 0x57 ||
      rows[load]?.opcode !== 0x51 || rows[store]?.opcode !== 0x52) return;
  // Only follow a straight line. Unknown producers retain the ordinary
  // meter and body checks, including the exact loop and access anchors.
  const previous = i => rows[i - 1].pc + rows[i - 1].width === rows[i].pc ? i - 1 : null;
  const trace = stackProducer(rows, model.hir, ok => requireField(ok, conflict), previous, entry);
  const link = (step, slot, index) => {
    const input = trace(step, slot);
    if (!(input < 0)) return;
    // The JUMP destination sits above the incoming register slots.
    const source = trace(jump, -input);
    if (!(store < source && source < jump) || ![0x01, 0x03].includes(rows[source].opcode)) return;
    const loc = model.occurrences.get(source + ".value"), p = values[index];
    requireField(loc?.step === source && loc.role === "value" && loc.precision === "direct" &&
      loc.start === p.start && loc.end === p.end && loc.readingStart === p.readingStart &&
      loc.readingEnd === p.readingEnd && loc.origins.length === 1 && loc.origins[0].kind === "operation" &&
      loc.origins[0].pc === rows[source].pc, conflict);
  };
  link(load, 0, 0);
  link(store, 0, 1);
  const cmp = guard - 2;
  if (cmp <= entry || ![0x10, 0x11].includes(rows[cmp].opcode)) return;
  for (const slot of [0, 1]) {
    const literal = trace(cmp, slot);
    if (literal > entry && pushes(model.sites[model.pcIndex.get(rows[literal].pc)], 32)) link(cmp, 1 - slot, 2);
  }
}

function checkIndexSteps(checks, model, rows) {
  if (!checks.size) return;
  const conflict = "循环位置与证书行不一致。";
  for (const loc of model.a.mapping) {
    const expected = checks.get(loc.start);
    if (!expected) continue;
    const row = rows[loc.step];
    const kind = row.opcode === 0x5b ? "loop-entry" : row.opcode === 0x56 ? "gas-checkpoint" : "operation";
    const gas = row.opcode === 0x5b ? 1 : row.opcode === 0x57 ? 10 : row.opcode === 0x56 ? 8 : 3;
    requireField(expected.count > 0 && loc.end === expected.end && loc.role === expected.role &&
      loc.readingStart === expected.readingStart && loc.readingEnd === expected.readingEnd &&
      model.occurrences.get(loc.step + "." + loc.role) === loc && row.opcode === expected.opcode &&
      row.width === 1 && row.gas === gas && loc.origins.some(o => o.kind === kind && o.pc === row.pc), conflict);
    const first = loc.step - expected.prior.length;
    if (row.opcode === 0x57)
      requireField(model.occurrences.get((first - 1) + ".statement")?.start === expected.entry, conflict);
    for (const [i, payment] of expected.prior.entries()) {
      const found = model.occurrences.get((first + i) + ".resource");
      requireField(found?.step === first + i && found.start === payment.start && found.end === payment.end &&
        found.readingStart === expected.readingStart && found.readingEnd === expected.readingEnd, conflict);
    }
    if (expected.updates) checkCopyUpdates(model, rows, loc.step, expected.updates, conflict);
    expected.count--;
  }
  for (const expected of checks.values()) requireField(!expected.count, conflict);
}

// The private loop starts with the caller's image and a word seed.
// Both registers must advance together. Check which registers are
// returned on break against the return type in the declaration.
function indexedImage(body, k, imageOnly, priced, def, metered) {
  const lines = body.split("\n");
  const start = "mut (x" + (k + 1) + ", x" + k + ") = (x0, ";
  const seed = lines[0].slice(start.length, -2);
  if (!lines[0].startsWith(start) || !lines[0].endsWith(");") ||
      !/^[0-9]/.test(seed) || !copyOperand(seed)) return false;
  if (lines[1]?.startsWith("  while ")) return indexedWhile(body, priced, k, imageOnly, def, metered);
  return lines[1] === (imageOnly ? "  loop -> bytes {" : "  loop -> (uint256, bytes) {") &&
    lines[2]?.startsWith("    let (x" + (k + 2) + ", x" + (k + 3) + ") = if ") &&
    lines.includes(imageOnly ? "      break x" + (k + 1) : "      break (x" + k + ", x" + (k + 1) + ")") &&
    lines.at(-4) === "    x" + k + " = x" + (k + 2) + ";" &&
    lines.at(-3) === "    x" + (k + 1) + " = x" + (k + 3) + ";" &&
    lines.at(-2) === "    continue" && lines.at(-1) === "  }";
}

// Match the complete expression, never an embedded string or a call
// name. The caller may already have checked a bound, but the helper
// itself only computes a word offset and reads with right-zero padding.
function indexedWord(body) {
  const found = /^unpack_bytes<uint256>\(slice_zero_padded\(x0, \(\(32 \+ \((?:32 \* x([12])|x([12]) \* 32)\)\) \+ x([12])\), 32\)\)$/.exec(body);
  if (!found) return;
  const index = Number(found[1] ?? found[2]), base = Number(found[3]);
  if (base !== index) return {base, index};
}

// A constant in a two-argument read requires the WordRead declaration.
// Check the complete signature and both bodies. A two-argument function
// with the same signature can perform an entirely different computation.
const wordLoadBody = "unpack_bytes<uint256>(slice_zero_padded(x0, x1, 32))";
const wordLoadFile = "@inline x2 = " + wordLoadBody + ";\n  @use(x2)";

// The same signature can compute arbitrary words. Only label a guard
// if its whole declaration agrees in both projections. The tuple is
// ordered as (nonempty, predecessor), even when the length is zero.
function boundRead(id, header, p, full, visible) {
  const prefix = "fn f" + id + "(x0: bytes, x1: uint256";
  const mode = header === prefix + ", x2: uint256) -> bool {\n  " ? "index" :
    header === prefix + ") -> bool {\n  " ? "nonempty" :
    header === prefix + ") -> (bool, uint256) {\n  " ? "last" : null;
  if (!mode) return;
  const test = mode === "index" ? "x2" : "0";
  const slot = mode === "index" ? "x3" : "x2";
  const body = mode === "last" ? "let x2 = " + wordLoadBody + ";\n  ((x2 != 0), (x2 - 1))" :
    "(" + test + " < " + wordLoadBody + ")";
  const raw = mode === "last" ? body :
    "@inline " + slot + " = " + wordLoadBody + ";\n  (" + test + " < @use(" + slot + "))";
  if (p.readingEnd - p.readingStart === body.length && p.end - p.start === raw.length &&
      decoder.decode(visible.subarray(p.readingStart, p.readingEnd)) === body &&
      decoder.decode(full.subarray(p.start, p.end)) === raw) return mode;
}

// A guard normally has a single failing arm. If the true arm is
// explicitly unit, the codec uses two full blocks, even for INVALID.
// Preserve the indentation limit and both closing delimiters.
const oneArm = {gap:" { ", close:" };", when:true};
function emptyThen(indent) {
  const deeper = indent.length < 16 ? indent + "  " : indent;
  return {gap:" {\n" + deeper + "()\n" + indent + "} else {\n" + deeper,
    close:"\n" + indent + "};", when:false};
}

function indentAt(bytes, at) {
  const start = bytes.lastIndexOf(10, at-1) + 1;
  let end = start;
  while (end < at && bytes[end] === 32) end++;
  return " ".repeat(end-start);
}

// The original EQ accepts values already equal to their cast. Check
// the wrapper as well as the comparison, so reversing only the sign
// cannot turn a passing edge into a failing one.
function castTest(visible, test, name, cast) {
  const read = (lo,hi) => decoder.decode(visible.subarray(lo,hi));
  const start = test.readingStart, end = test.readingEnd;
  const term = read(start,end);
  const equal = term === "(" + name + " == " + cast + ")";
  const wrapped = equal && start >= 5 && read(start-5,start) === "if !(";
  if (!wrapped && (start < 3 || read(start-3,start) !== "if ")) return false;
  if (!equal && term !== "(" + name + " != " + cast + ")") return false;
  if (wrapped && visible[end] !== 41) return false;
  const at = end + Number(wrapped);
  if (read(at,at+2) !== " {") return false;
  const {gap} = emptyThen(indentAt(visible,start));
  return (read(at,at+gap.length) === gap) === (equal && !wrapped);
}

// A call pays for the load and the comparison. Returning an index also
// charges for subtraction between them. Step over the parsed tokens so
// commas inside memory prices do not separate arguments.
function checkBoundCall(def, use, head, call, full, visible, {charges}, conflict, functions) {
  const text = decoder.decode(full.subarray(use.start, use.end));
  const args = call.slice(head.length, -1).split(", ");
  const last = def.boundRead === "last";
  const tails = [];
  let at = head.length;
  for (let i = 0; i < (last ? 3 : 2); i++) {
    requireField(text.startsWith("@gas(", at), conflict);
    at += 5;
    for (;;) {
      const price = charges.get(use.start + at);
      requireField(price && price.readingStart === use.readingStart + head.length &&
        price.end > use.start + at && price.end < use.end, conflict);
      at = price.end - use.start;
      const sep = text.slice(at, at + 2);
      at += 2;
      if (sep === ") ") {
        tails.push(price.fee);
        break;
      }
      requireField(sep === ", ", conflict);
    }
  }
  // The caller can keep an immutable local after the price has folded
  // its offset to a literal. Resolve the name in this call's scope.
  const load = memoryCharge.exec(tails[0]);
  requireField(text.slice(at) === call.slice(head.length) && load &&
    load[2] === "32" && load[3] === "0" &&
    imageOffset(visible, use.readingStart, args[1], load[1], null, null, functions) && tails.at(-1) === "10", conflict);
  if (!last) return;
  const line = visible.lastIndexOf(10, use.readingStart - 1) + 1;
  const outputs = /^ *let \((x\d+), (x\d+)\) = $/.exec(decoder.decode(visible.subarray(line, use.readingStart)));
  const next = visible.indexOf(10, use.readingEnd + 2);
  const rest = decoder.decode(visible.subarray(use.readingEnd, next < 0 ? visible.length : next));
  const branch = /^;\n *if (x\d+|!\(x\d+\)) \{/.exec(rest);
  requireField(tails[1] === "3" && outputs && outputs[1] !== outputs[2] && branch &&
    (branch[1] === outputs[1] || branch[1] === "!(" + outputs[1] + ")") &&
    decoder.decode(full.subarray(use.end, use.end + branch[0].length)) === branch[0], conflict);
  (def.indexResults ??= new Map()).set(use, {flag:outputs[1], index:outputs[2]});
}

function wordLoadArgument(call) {
  const offset = /^f\d+\(buffer, (x(?:0|[1-9]\d*)|0|[1-9]\d{0,4})\)$/.exec(call)?.[1];
  return offset && (offset.startsWith("x") || (offset !== "64" && Number(offset) < 65536));
}

// The second read has its own expansion charge inside the helper.
// Check the projections for both the dedicated constant reader and
// an ordinary shared body with the same signature and two local offsets.
function wordPairText(paid) {
  const second = paid ? "@gas(3, memory(3, x2, 32, 0)) " : "";
  return "let x3 = " + wordLoadBody + ";\n  let x4 = " + second +
    "unpack_bytes<uint256>(slice_zero_padded(x0, x2, 32));\n  (x3, x4)";
}

const pairReading = wordPairText(false);
const pairFormal = wordPairText(true);

function wordPairArguments(call) {
  const match = /^f\d+\(buffer, (0|[1-9]\d{0,4}), (0|[1-9]\d{0,4})\)$/.exec(call);
  if (match) return match.slice(1).every(s => s !== "64" && Number(s) < 65536);
  return /^f\d+\(buffer, x(?:0|[1-9]\d*), x(?:0|[1-9]\d*)\)$/.test(call);
}

// A helper consisting entirely of increments can disappear into one
// arithmetic expression in the reading. Rebuild it in use order. Each
// additional increment must advance past its own metered memory range.
function offsetChain(reading, text, start, charges) {
  const lines = text.split(";\n  ");
  const last = lines.length - 1;
  const first = /^@inline x1 = \(x0 \+ (0|[1-9]\d{0,4})\)$/.exec(lines[0]);
  if (!first || last < 2 || lines[last] !== "@use(x" + last + ")") return;
  let sum = Number(first[1]), value = "(x0 + " + sum + ")";
  let at = start + lines[0].length + 4;
  const increments = [sum];
  for (let n = 2; n <= last; n++) {
    const prev = "x" + (n - 1);
    const line = lines[n - 1];
    const prefix = "@inline x" + n + " = @gas(";
    const suffix = ") (@use(" + prev + ") + ";
    const split = line.indexOf(suffix);
    if (!line.startsWith(prefix) || split <= prefix.length || !line.endsWith(")")) return;
    const stride = line.slice(split + suffix.length, -1);
    if (!/^[1-9]\d{0,4}$/.test(stride)) return;
    sum += Number(stride);
    if (sum >= 65536) return;
    let seen = false;
    for (let p = at + prefix.length; p < at + split;) {
      const fee = charges.get(p);
      if (!fee || fee.end <= p || fee.end > at + split) return;
      const block = memoryCharge.exec(fee.fee);
      if (block && block[1] === prev && block[2] === stride && block[3] === "0") seen = true;
      else if (!/^\d+$/.test(fee.fee)) return;
      if (fee.end !== at + split && line.slice(fee.end - at, fee.end - at + 2) !== ", ") return;
      p = fee.end + 2;
    }
    if (!seen) return;
    value = "(" + value + " + " + stride + ")";
    increments.push(Number(stride));
    at += line.length + 4;
  }
  return value === reading ? {sum, increments} : undefined;
}

// An ordered pair of tests can share a failure builder. Match the
// condition at this specific call, including casts and literal operands.
const guardWord = String.raw`(?:x(?:0|[1-9]\d*)|cast<address>\(x(?:0|[1-9]\d*)\)|0|[1-9]\d{0,4}|0x[1-9a-f][0-9a-f]{4,63})`;
const guardExpression = String.raw`\(${guardWord} != ${guardWord}\)`;
const guardTest = new RegExp("^" + guardExpression + "$");
function supportedGuard(test) {
  return guardTest.test(test) &&
    test.slice(1, -1).split(" != ").every(x => !/^\d+$/.test(x) || Number(x) < 65536);
}
const guardLink = new RegExp("^;\\n *\\((" + guardExpression + ") \\|\\| revert $");

function choiceGuard(body, inputs) {
  const line = body.indexOf("\n");
  const term = body.slice(3, line - 2);
  const words = "(x" + inputs + "..x" + (inputs + 2) + ")";
  if (!supportedGuard(term) || !body.startsWith("if " + term + " {\n    let " + words + " = if ") ||
      !body.endsWith("\n    " + words + "\n  } else {\n    (0, 0, false)\n  }")) return;
  if ([...term.matchAll(/\bx(\d+)\b/g)].every(m => Number(m[1]) < inputs)) return term;
}

// Show the literal used to construct a failure only for the complete
// cursor, size and window expressions below. A call may still run out
// of gas or return a slice affected by previous writes.
function errorLiteral(body) {
  const rows = body.split("\n    ");
  const [cursor, ...rest] = rows;
  if (cursor !== "let x2 = unpack_bytes<uint256>(slice_zero_padded(x0, 64, 32));") return;
  // One offset can stay as a separate priced binding when its next
  // operation falls outside the codec's inlining budget.
  const split = rest.length === 5 && rest[0] === "let x3 = (x2 + 4);" &&
    rest[1] === "let x5 = ((x2 + 36) + 32);";
  if (rest.length !== 4 && !split) return;
  const [pointer, load, size, window] = split ? rest.slice(1) : rest;
  const match = /^(abi\.error_(copy|words)_window\(x0, x2, (ascii"[\x20-\x21\x23-\x5b\x5d-\x7e]*"|hex"(?:[0-9a-f]{2})*"), )x6, (x[78])\)$/.exec(window);
  if (!match || load !== "let x6 = unpack_bytes<uint256>(" + match[1] + "64, 32));") return;
  const count = match[3].startsWith("ascii") ? match[3].length - 7 : (match[3].length - 5) / 2;
  if (match[2] === "copy") {
    if (match[4] !== "x7" || count <= 32 || count > 64 ||
        pointer !== "let x5 = (32 + (32 + (4 + x2)));" || size !== "let x7 = ((64 + x5) - x6);") return;
  } else if (match[4] !== "x8" || count < 1 || count > 32 ||
             !(split || pointer === "let x5 = (((x2 + 4) + 32) + 32);") || size !== "let x8 = (100 + (x2 - x6));") return;
  return match[3];
}

function guardMessages(body) {
  if (!body.startsWith("if x1 {\n    ") || !body.endsWith("\n  }")) return;
  const arms = body.slice("if x1 {\n    ".length, -4).split("\n  } else {\n    ");
  if (arms.length !== 2) return;
  const first = errorLiteral(arms[1]), second = errorLiteral(arms[0]);
  if (first && second) return [first, second];
}

// The same call expression can legitimately have two source REVERTs.
// Retain their separate PC and step identities in the ordinary mapping.
function guardExits(defs, rows, locations, occurrences) {
  const calls = new Map();
  for (const d of defs) if (d.failure && d.ordered) {
    for (const use of d.calls) calls.set(use.readingStart - 7, d.ordered.get(use));
  }
  if (!calls.size) return;
  for (const loc of locations) {
    if (loc.role !== "statement" || rows[loc.step].opcode !== 0xfd) continue;
    const pair = calls.get(loc.readingStart);
    if (!pair || loc.readingEnd !== pair.exit.readingEnd ||
        loc.start + 7 !== pair.exit.start || loc.end !== pair.exit.end) continue;
    const [origin] = loc.origins;
    requireField(loc.origins.length === 1 && origin.kind === "operation" && origin.pc === rows[loc.step].pc,
      "回退调用的退出位置与来源不一致。");
    pair.exits.push(loc.step);
  }
  for (const d of defs) if (d.failure && d.ordered) {
    for (const use of d.calls) {
      const pair = d.ordered.get(use);
      const [first, second] = pair.exits;
      requireField(pair.exits.length === 2 && first < second, "回退调用缺少对应的两处退出指令。");
      // Show the two PCs only if the price immediately before each
      // REVERT independently identifies the right arm of this helper.
      const before = step => occurrences.get((step - 1) + ".resource");
      const early = before(first), late = before(second);
      if (early?.role === "resource" && early.step === first - 1 && early.start >= d.pivot && early.end <= d.body.end &&
          late?.role === "resource" && late.step === second - 1 && late.start >= d.body.start && late.end <= d.pivot)
        pair.pcs = [rows[first].pc, rows[second].pc];
    }
  }
}

function guardedCalls(calls, defs, visible, conflict) {
  const details = new Map();
  for (const [i, {id, use, condition}] of calls.entries()) {
    if (!condition) continue;
    const previous = calls[i - 1];
    const leading = defs[previous?.id]?.choice;
    requireField(leading && defs[id].failure && !details.has(previous.use), conflict);
    const site = previous.use;
    const gap = decoder.decode(visible.subarray(site.readingEnd, use.readingStart));
    const second = guardLink.exec(gap)?.[1];
    const call = decoder.decode(visible.subarray(site.readingStart, site.readingEnd));
    const args = call.slice(call.indexOf("(") + 1, -1).split(", ");
    const test = leading.replace(/\bx(\d+)\b/g, (_, k) => args[k]);
    requireField(test === condition && second && supportedGuard(second) && visible[use.readingEnd] === 41, conflict);
    const start = visible.lastIndexOf(10, site.readingStart - 1) + 1;
    const head = decoder.decode(visible.subarray(start, site.readingStart));
    const named = /^ *let \((x\d+), (x\d+), (?:x\d+|_)\) = $/.exec(head);
    const range = /^ *let \(x(\d+)\.\.x(\d+)\) = $/.exec(head);
    const values = named ? named.slice(1, 3) : range && Number(range[2]) === Number(range[1]) + 2 ?
      ["x" + range[1], "x" + (Number(range[1]) + 1)] : null;
    requireField(values && values[0] !== values[1], conflict);
    const compared = second.slice(1, -1).split(" != ");
    const zero = s => s === "0" || values.includes(s) || values.some(v => s === "cast<address>(" + v + ")");
    const info = {gate:site, exit:use, test, second, action:"f" + id, checked:compared.every(zero),
      messages:defs[id].messages, exits:[]};
    details.set(site,info);
    details.set(use,info);
  }
  for (const call of calls) if (call.pricedChoice) requireField(details.has(call.use), conflict);
  if (!details.size) return;
  for (const d of defs) {
    if (!d.calls.some(u => details.has(u))) continue;
    requireField(d.calls.every(u => details.has(u)) && (d.choice || d.pivot), conflict);
    d.ordered = details;
  }
}

// Function bodies are shared, while every use has its own leading
// payments. Validate the actual call and body in both byte projections.
// A padded range reads its final cursor from the selected byte image.
// Match every use of the length, mask, destination and returned range.
const paddedRangeBody = `let x3 = (x1 + x2);
  let x4 = (31 & x1);
  let (_, x11, x12) = if (x4 == 0) {
    (x4, x3, x0)
  } else {
    let x5 = (x3 - x4);
    let x6 = unpack_bytes<uint256>(slice_zero_padded(x0, x5, 32));
    let x9 = overlay(x0, x5, pack_bytes<uint256>((evm.not((evm.exp(256, (32 - x4)) - 1)) & x6)));
    (x4, (32 + x5), x9)
  };
  let x13 = unpack_bytes<uint256>(slice_zero_padded(x12, 64, 32));
  let x14 = (x11 - x13);
  (x13, x14, x12)`;

// A single-word join drops the unused remainder in both arms and
// shifts the following locals down by one. Only derive the second
// exact spelling from our template. Never rewrite the supplied body.
const scalarPaddedRangeBody = paddedRangeBody
  .replace("(_, x11, x12)", "(x11, x12)")
  .replace("(x4, x3, x0)", "(x3, x0)")
  .replace("(x4, (32 + x5), x9)", "((32 + x5), x9)")
  .replace(/\bx1[1-4]\b/g, name => "x" + (Number(name.slice(1)) - 1));

// A straight-line helper can start with one call to an earlier helper.
// Its first two locals receive the word and the updated buffer. Validate
// the declaration and both byte ranges before using an internal call.
function innerCalls(defs, full, visible, conflict) {
  const expected = new Map();
  for (const outer of defs) {
    const b = outer.body;
    const body = decoder.decode(visible.subarray(b.readingStart, b.readingEnd));
    for (const hit of body.matchAll(/"[^"\n]*"|\bf(\d+)\(/g)) {
      if (!hit[1]) continue;
      const inner = defs[Number(hit[1])];
      requireField(inner && inner.id < outer.id && !inner.composed && !outer.composed &&
        inner.buffered && outer.buffered && !inner.header.includes(": bool") && !outer.header.includes(": bool") &&
        inner.header.endsWith(" -> (uint256, bytes) {") && outer.header.endsWith("bytes) {") &&
        outer.inputs <= 7 && inner.inputs <= outer.inputs && outer.calls.length >= 4, conflict);
      const n = outer.inputs;
      const bind = "let (x" + n + ", x" + (n + 1) + ") = ";
      const args = Array.from({length:inner.inputs}, (_, i) => "x" + i);
      const call = "f" + inner.id + "(" + args.join(", ") + ")";
      const line = bind + call + ";\n  ";
      requireField(hit.index === bind.length && body.startsWith(line) &&
        decoder.decode(full.subarray(b.start, b.start + line.length)) === line, conflict);
      const start = b.start + bind.length;
      const readingStart = b.readingStart + bind.length;
      outer.composed = {callee:inner.id, count:inner.inputs, word:"x" + n, image:"x" + (n + 1)};
      expected.set(start, {inner, outer, readingStart, width:call.length});
    }
  }
  return expected;
}

const imageTuple = / -> \((?:(?:uint256, )+|bytes, uint256, uint256, )bytes\) \{$/;

function imageWords(text, image) {
  for (const [name,id] of text.matchAll(/\bx(\d+)\b/g))
    if (name === image || Number(id) >= 65536) return false;
  return true;
}

// A byte result is the last, uniquely named slot of a tuple with the
// declared arity. Compact bindings name the same consecutive slots.
function imageResult(header, line, conflict) {
  if (header.endsWith(" -> bytes {")) {
    requireField(/^ *buffer = $/.test(line), conflict);
    return;
  }
  const result = imageTuple.exec(header);
  const names = /^ *let \(([^)]+)\) = $/.exec(line)?.[1];
  requireField(result && names, conflict);
  const count = result[0].split(", ").length;
  const span = /^x(0|[1-9]\d*)\.\.x(0|[1-9]\d*)$/.exec(names);
  if (span) {
    requireField(nat(Number(span[2])) && Number(span[2]) - Number(span[1]) === count - 1, conflict);
    return "x" + span[2];
  }
  // A caller may discard unused words. Discards still occupy their
  // declared slots and cannot replace the byte result at the end.
  const slots = names.split(", "), named = slots.filter(x => x !== "_");
  requireField(slots.length === count && slots.at(-1) !== "_" && new Set(named).size === named.length &&
    named.every(x => /^x(?:0|[1-9]\d*)$/.test(x) && nat(Number(x.slice(1)))), conflict);
  return slots.at(-1);
}

// Use the projection's parsed fees. A dynamic charge may itself contain
// commas. The reading links must cover exactly the operand being charged.
function imageMeter(metered, start, readingStart, readingEnd, conflict) {
  const prices = [];
  let at = start + 5; // @gas(
  do {
    const price = metered.charges.get(at);
    requireField(price?.readingStart === readingStart && !price.image, conflict);
    price.readingEnd = readingEnd;
    price.image = true;
    prices.push(price);
    at = price.end + 2; // ", " or ") "
  } while (metered.charges.has(at));
  return {prices, end:at};
}

// Fee operands always print constants in decimal.
const imageDecimal = s => s.startsWith("0x") ? BigInt(s).toString() : s;

// The shift must be a paid operation in this very write, preceded by
// the literal PUSH that supplies its amount. Other setup instructions
// can occur between SAR and MSTORE. The paired value has its own span.
function storedShift(model, rows, last, {count, amount, start, readingStart, width}) {
  const first = last + 1 - count;
  if (first < 0) return false;
  for (let step = first + 1; step <= last; step++) {
    const row = rows[step], prev = rows[step - 1];
    if (row.opcode !== 0x1d || row.width !== 1 || row.gas !== 3 || prev.pc + prev.width !== row.pc) continue;
    const loc = model.occurrences.get(step + ".value");
    if (loc?.role !== "value" || loc.step !== step || loc.start !== start || loc.end !== start + width ||
        loc.readingStart !== readingStart || loc.readingEnd !== readingStart + width) continue;
    return loc.precision === "direct" && loc.origins.length === 1 &&
      loc.origins[0].pc === row.pc && loc.origins[0].kind === "operation" &&
      (prev.opcode === 0x5f ? prev.gas === 2 && amount === "0" :
        prev.gas === 3 && pushes(model.sites[model.pcIndex.get(prev.pc)], amount));
  }
  return false;
}

// A compact binding and an explicit tuple expose the same ordered slots.
// Do not infer a slot merely because another local has a nearby number.
function imageSlot(list, name) {
  const span = /^x(\d+)\.\.x(\d+)$/.exec(list);
  if (!span) return list.split(", ").indexOf(name);
  const i = Number(name.slice(1));
  return i >= Number(span[1]) && i <= Number(span[2]) ? i - Number(span[1]) : -1;
}

function imageArity(names) {
  if (!names) return 1;
  const span = /^x(\d+)\.\.x(\d+)$/.exec(names);
  return span ? Number(span[2]) - Number(span[1]) + 1 : names.split(", ").length;
}

// Search earlier declarations in this block and its enclosing blocks.
// A sibling arm can reuse the very same local numbers. Stop at a new
// function or a shadowing binding, even if the value is not a literal.
function imageLocal(visible, at, name) {
  let end = visible.lastIndexOf(10, at - 1);
  // Printed indentation is capped; braces still delimit every arm.
  let closed = 0;
  for (let left = 65536; left && end > 0; left--) {
    const first = visible.lastIndexOf(10, end - 1) + 1;
    let p = first;
    while (p < end && visible[p] === 32) p++;
    if (visible[p] === 102 && visible[p+1] === 110 && visible[p+2] === 32) return; // fn
    const open = visible[end-1] === 123;
    const inside = open && !closed;
    if (open && closed) closed--;
    if (visible[p] === 125) closed++;
    if (!closed && !inside) {
      const line = decoder.decode(visible.subarray(p, end));
      if (line === 'mut buffer = hex"";') return;
      const declared = /^(let|mut) (?:\(([^)]+)\)|(x\d+)) = (.*)$/.exec(line);
      if (declared && (declared[3] === name || declared[2] && imageSlot(declared[2], name) >= 0))
        return {slot:declared[3] === name, plain:declared[1] === "let", rhs:declared[4], names:declared[2], end};
    }
    end = first - 1;
  }
}

// A local can be the result of an earlier invocation. Require this
// very use, not just a helper with a matching result signature.
function imageCaller(local, functions) {
  if (!local?.plain) return;
  const id = /^f(\d+)\(.*\);$/.exec(local.rhs)?.[1];
  if (id === undefined) return;
  const def = functions[id];
  const use = def?.calls.find(u => u.readingEnd === local.end-1 && u.readingStart === local.end-local.rhs.length);
  if (use) return {def, use};
}

// The language compresses only runs of three to 128 consecutive locals.
// Nonconsecutive binders keep their written order. A discard occupies a
// result slot and cannot supply a value.
function offsetSlots(names, binding) {
  const span = /^x(0|[1-9]\d*)\.\.x(0|[1-9]\d*)$/.exec(names);
  if (span) {
    const first = Number(span[1]), last = Number(span[2]);
    const count = last - first + 1;
    if (!nat(first) || !nat(last) || count < 3 || count > 128) return;
    return Array.from({length:count}, (_, i) => "x" + (first + i));
  }
  const slots = names.split(", ");
  const used = binding ? slots.filter(s => s !== "_") : slots;
  if (slots.length < 2 || (binding && new Set(used).size !== used.length)) return;
  if (used.every(s => /^x(?:0|[1-9]\d*)$/.test(s) && nat(Number(s.slice(1))))) return slots;
}

function imageOffset(visible, at, arg, fee, binding, def, functions) {
  if (!copyOperand(arg)) return false;
  if (imageDecimal(arg) === fee) return true;
  if (!/^x\d+$/.test(arg) || !/^\d+$/.test(fee)) return false;
  if (!def && functions) {
    const caller = imageLocal(visible, at, arg);
    def = imageCaller(caller, functions)?.def;
    if (def && caller.names) binding = "let (" + caller.names + ") = ";
  }
  const targets = binding && /^ *let \(([^)]+)\) = $/.exec(binding)?.[1];
  const slot = targets ? imageSlot(targets, arg) : -1;
  if (slot >= 0) {
    // Cross exactly the recorded call. The declaration and the caller
    // can use different local numbers and different tuple spellings.
    const caller = offsetSlots(targets, true);
    if (!def || caller?.[slot] !== arg) return false;
    const count = caller.length;
    const compact = count >= 3 && count <= 128 && def.header.endsWith(" -> (uint256*" + count + ") {");
    if (!compact) {
      const result = / -> \(((?:uint256, )+(?:uint256|bytes))\) \{$/.exec(def.header)?.[1]?.split(", ");
      if (result?.length !== count || result[slot] !== "uint256") return false;
    }
    const b = def.body;
    const body = visible.subarray(b.readingStart, b.readingEnd);
    const start = body.lastIndexOf(10) + 1;
    const line = decoder.decode(body.subarray(start));
    const tuple = /^ *\(([^)]+)\)$/.exec(line)?.[1];
    const outputs = tuple && offsetSlots(tuple, false);
    if (outputs?.length !== count) return false;
    visible = body;
    at = start + line.indexOf("(");
    if (imageTuple.test(def.header)) {
      // A compact range also names the byte result. It cannot repeat
      // a word slot or name an inlined value absent from this scope.
      const image = outputs.at(-1);
      if (outputs.indexOf(image) !== count-1 ||
          !(def.buffered && image === "x0") && !imageLocal(body, at, image)) return false;
    }
    arg = outputs[slot];
  }
  const local = imageLocal(visible, at, arg);
  const value = local?.plain && local.slot && /^(\w+);$/.exec(local.rhs)?.[1];
  return !!value && !value.startsWith("x") && copyOperand(value) && imageDecimal(value) === fee;
}

// Only a single binary operation on canonical words can be forwarded.
// The result still needs its own source location in both projections.
function imageCalculation(text, copy) {
  if (!text) return;
  const infix = /^\((\w+) (\+|-|\*|\/|%|&|\||\^|<<|>>) (\w+)\)$/.exec(text);
  const evm = /^evm\.(signextend|byte)\((\w+), (x\d+)\)$/.exec(text);
  const size = !copy && /^\((x\d+) \+ abi\.dynamic_size\((x\d+)\)\)$/.exec(text);
  if (size && copyOperand(size[1]) && copyOperand(size[2]))
    return {a:size[1], op:"+", b:size[2], text, dynamic:true};
  if (!infix && !evm) return;
  const [,a,op,b] = infix || [text,evm[2],evm[1],evm[3]];
  if (!copyOperand(a) || !copyOperand(b) || !a.startsWith("x") && !b.startsWith("x")) return;
  if (copy && op !== "+") return;
  return {a,op,b,text};
}

// Constant folding may have replaced a loaded word, or arithmetic on
// that word, with its literal value. Accept the exact direct occurrence
// of that producer when the stack expression itself is not closed.
function imageConstant(model, index, budget, slots, visible) {
  const n = slots.word(index, budget);
  if (n !== undefined) return n;
  const row = model.a.formal.certificate.rows[index];
  const loc = model.occurrences.get(index + ".value");
  if (row && [1, 2, 3, 0x51].includes(row.opcode) && loc?.step === index &&
      loc.role === "value" && loc.precision === "direct" && loc.origins.length === 1 &&
      loc.origins[0].pc === row.pc && loc.origins[0].kind === "operation" &&
      loc.readingEnd - loc.readingStart <= 66) {
    const token = decoder.decode(visible.subarray(loc.readingStart, loc.readingEnd));
    if (/^\d/.test(token) && copyOperand(token)) return BigInt(token);
  }
}

// Resolve a named result of this very declaration back to its caller
// slot. A different helper may legitimately use the same local name.
function imageActual(model, index, expr) {
  const loc = model.occurrences.get(index + ".value");
  if (!loc || loc.step !== index || loc.role !== "value" || loc.precision !== "direct") return;
  const {visible, def, binding} = expr;
  const start = visible.lastIndexOf(10, loc.readingStart - 1) + 1;
  const name = /^ *let (x\d+) = $/.exec(decoder.decode(visible.subarray(start, loc.readingStart)))?.[1];
  if (!name) return;
  if (loc.readingStart >= model.functions.at(-1).body.readingEnd) return name;
  if (loc.readingStart < def.body.readingStart || loc.readingEnd > def.body.readingEnd) return;
  const end = def.body.readingEnd;
  const tuple = decoder.decode(visible.subarray(visible.lastIndexOf(10, end - 1) + 1, end));
  const result = /^ *\((x\d+(?:, x\d+)+)\)$/.exec(tuple)?.[1];
  const caller = /^ *let \(([^)]+)\) = $/.exec(binding)?.[1];
  if (!result || !caller) return;
  const at = result.split(", ").indexOf(name);
  if (at < 0) return;
  const range = /^x(\d+)\.\.x\d+$/.exec(caller);
  return range ? "x" + (Number(range[1]) + at) : caller.split(", ")[at];
}

// A branch may return a single word or a tuple. Ignore separators
// inside the other slots' subexpressions.
function imageProjection(line, count, slot) {
  if (count === 1) return line;
  const span = /^\(x(\d+)\.\.x(\d+)\)$/.exec(line);
  if (span) return Number(span[2]) - Number(span[1]) + 1 === count ? "x" + (Number(span[1])+slot) : undefined;
  if (!line.startsWith("(") || !line.endsWith(")") || line.includes('"')) return;
  let depth = 0, index = 0, from = 1, hit;
  for (let i = 1; i < line.length; i++) {
    if (!depth && (i === line.length-1 || line.startsWith(", ", i))) {
      if (index++ === slot) hit = line.slice(from, i);
      from = i+2;
    } else if (line[i] === "(") depth++;
    else if (line[i] === ")" && --depth < 0) return;
  }
  if (!depth && index === count) return hit;
}

// A loop can prepend the loaded bound to its outgoing registers.
// Only follow an unchanged register back to the exact outer binding.
// The bound itself is a fresh local, never an alias of the initializer.
function imageLoopWord(visible, local, name, source, loc, lines, init, body) {
  const out = offsetSlots(local.names, true), regs = offsetSlots(init[1], true);
  const next = offsetSlots(body[1], true), values = init[2].slice(1,-1).split(", ");
  if (!local.plain || !out || !regs || !next || out.length !== regs.length + 1 || out.length > 128 ||
      next.length !== regs.length || values.length !== regs.length || !values.every(copyOperand)) return false;
  const i = out.indexOf(name) - 1;
  if (i < 0 || !/^x\d+$/.test(source) || values.indexOf(source) !== i || values.lastIndexOf(source) !== i ||
      loc?.role !== "value" || loc.precision !== "direct") return false;
  const load = /^let (x(?:0|[1-9]\d*)) = unpack_bytes<uint256>\(slice_zero_padded\(buffer, (x\d+), 32\)\);$/.exec(lines[3]);
  const test = /^if \((x\d+) >= unpack_bytes<uint256>\(slice_zero_padded\(buffer, (x\d+), 32\)\)\) \{$/.exec(lines[4]);
  if (!load || !test || !regs.includes(load[2]) || !regs.includes(test[1]) || test[2] !== load[1] ||
      lines[2] !== "let (" + body[1] + ") = {" || lines[5] !== "break (" + [load[1], ...regs].join(", ") + ")" ||
      lines[6] !== "} else {") return false;
  const names = [...out, ...regs, ...next, load[1], source];
  if (new Set(names).size !== names.length || names.includes("_")) return false;
  const set = lines.indexOf("set " + init[1] + " = " + body[1] + ";");
  const tuple = /^\(([^)]+)\)$/.exec(lines[set-3])?.[1];
  const update = tuple && offsetSlots(tuple, true);
  if (set < 10 || lines[set-1] !== "};" || lines[set-2] !== "}" ||
      lines[set+1] !== "continue" || lines[set+2] !== "}" || lines[set+3] !== "};" ||
      update?.length !== regs.length || update.includes("_") || update[i] !== regs[i]) return false;
  let depth = 0;
  for (const line of lines.slice(7,set-3)) {
    const binding = /^(?:let|mut) \(([^)]+)\) = /.exec(line)?.[1];
    if (binding && imageSlot(binding, regs[i]) >= 0) return false;
    if (/\b(?:break|continue|set)\b/.test(line) || line.match(/\bx\d+\b/g)?.includes(regs[i])) return false;
    if (line.startsWith("}") && --depth < 0) return false;
    if (line.endsWith("{")) depth++;
  }
  const prior = imageLocal(visible, local.end, source);
  return !depth && !!prior?.plain && prior.slot &&
    prior.end - prior.rhs.length === loc.readingStart && prior.end === loc.readingEnd + 1;
}

// The first producer of a loop register can be its initializer.
// Conditional bindings can pass a word along in different slots.
// Always move to an earlier declaration and bound the entire search.
function imageAlias(visible, at, name, source, loc, budget = {left:64, seen:new Set()}) {
  if (budget.left-- <= 0) return false;
  const local = imageLocal(visible, at, name);
  if (!local) return false;
  const key = local.end + "/" + name;
  if (budget.seen.has(key)) return false;
  budget.seen.add(key);
  if (budget.functions) {
    const call = imageCaller(local, budget.functions);
    if (call) return imageReturned(visible, local, name, call, loc);
  }
  const slot = local.slot ? 0 : imageSlot(local.names, name);
  const count = imageArity(local.names);
  const match = (first, line) => {
    const value = imageProjection(line, count, slot);
    return value === source || /^x\d+$/.test(value) && imageAlias(visible, first, value, source, loc, budget);
  };
  if (local.rhs.endsWith(";")) return match(local.end, local.rhs.slice(0,-1));
  // A zero-iteration edge reaches the initial tuple through break.
  if (local.rhs === "{" && !local.slot) {
    const bytes = visible.subarray(local.end+1, Math.min(at,local.end+8192));
    const lines = decoder.decode(bytes).split("\n",64).map(s => s.trim());
    const names = /^(?:x\d+\.\.x\d+|x\d+(?:, x\d+)+)$/;
    const init = /^mut \(([^)]+)\) = (\(.+\));$/.exec(lines[0]);
    const body = /^let \(([^)]+)\) = (?:if .+ )?\{$/.exec(lines[2]);
    const words = /^loop -> \((uint256(?:, uint256)*|uint256\*\d+)\) \{$/.exec(lines[1])?.[1];
    if (!init || !body || !names.test(init[1]) || !names.test(body[1]) ||
        !(words === "uint256*" + count || words?.split(", ").length === count)) return false;
    if (imageArity(init[1]) === count-1)
      return imageLoopWord(visible, local, name, source, loc, lines, init, body);
    if (imageArity(init[1]) !== count || imageArity(body[1]) !== count) return false;
    for (const line of lines.slice(3)) {
      if (line === "break (" + init[1] + ")") return match(local.end,init[2]);
      if (/^(?:set |x\d+ = |break |continue|\})/.test(line)) return false;
    }
    return false;
  }
  if (!local.rhs.endsWith("{")) return false;
  // A nested conditional can itself be the result of an arm.
  // A statement ending in "};" discards its result. Its tuple cannot
  // provide any of the enclosing binding's result slots.
  const scopes = [{open:local.end, arm:local.end, tail:true}];
  for (let i = local.end+1; i < at;) {
    const end = visible.indexOf(10, i);
    if (end < i || end > at) return false;
    let first = i;
    while (first < end && visible[first] === 32) first++;
    const scope = scopes.at(-1);
    if (visible[first] === 125) {
      const line = decoder.decode(visible.subarray(first, end));
      if (line.startsWith("} else ")) scope.arm = end;
      else {
        if (scopes.length === 1) return false;
        scopes.pop();
        if (scope.found && line === "}") {
          if (scopes.length === 1) return true;
          scopes.at(-1).found = true;
        }
      }
    } else if (visible[end-1] === 123) {
      const branch = decoder.decode(visible.subarray(first, end)).startsWith("if ");
      scopes.push({open:end, arm:end, tail:scope.tail && branch});
    } else if (scope.tail && (visible[first] === 40 || visible[first] === 120 ||
        visible[first] >= 48 && visible[first] <= 57 || local.slot && loc.readingStart === first &&
        loc.readingEnd === end && budget.terminal?.()) &&
        scopes.every(s => loc.readingStart < s.open || loc.readingStart > s.arm && loc.readingEnd <= end) &&
        match(first, decoder.decode(visible.subarray(first, end)))) {
      if (scopes.length === 1) return true;
      scope.found = true;
    }
    i = end+1;
  }
  return false;
}

// This nested word is the nine-instruction round-up and length prefix.
// Check the exact two ranges and every operation in order.
function imageDynamic(model, i, expression) {
  const loc = model.occurrences.get(i + ".value");
  const width = ("abi.dynamic_size(" + expression.b + ")").length;
  const end = expression.start + expression.text.length - 1;
  const readingEnd = expression.readingStart + expression.text.length - 1;
  if (i < 8 || loc?.step !== i || loc.role !== "value" || loc.precision !== "direct" ||
      loc.start !== end-width || loc.end !== end || loc.readingStart !== readingEnd-width ||
      loc.readingEnd !== readingEnd || loc.origins.length !== 9) return false;
  const rows = model.a.formal.certificate.rows;
  const bytes = ["0x601f","0x01","0x6020","0x80","0x91","0x04","0x02","0x6020","0x01"];
  return bytes.every((code,k) => {
    const row = rows[i-8+k], origin = loc.origins[(k+1)%9];
    return model.sites[model.pcIndex.get(row.pc)].bytes === code && row.gas === model.hir[row.pc].baseGas &&
      origin.kind === "operation" && origin.pc === row.pc && (!k || rows[i-9+k].pc + rows[i-9+k].width === row.pc);
  });
}

// On a shared branch the stack begins in the region's register bank.
// A two-element transfer appends one word after the preserved prefix.
// Locate the same incoming height on every edge and count down from it.
function imageRegister(model, region, slot, name, local, visible) {
  const regions = model.a.formal.certificate.regions;
  const width = !local.plain && /^x0\.\.x(\d+)$/.exec(local.names)?.[1];
  const height = Number(name.slice(1)) + slot;
  if (!width || height > Number(width) || height > 1024 || name === "x0" ||
      !Array.isArray(region.jumps) || !region.jumps.length) return false;
  let exact = false;
  const tag = String(region.tag);
  return region.jumps.every(j => {
    const from = regions.find(r => r?.body && r.body.readingStart <= j?.readingStart && r.body.readingEnd >= j.readingEnd);
    const text = decoder.decode(visible.subarray(j.readingStart, j.readingEnd));
    if (from) {
      // A tag-only transfer preserves every incoming word.
      exact = true;
      return text === tag ? from.preserved === height :
        from.preserved === height-1 && imageProjection(text, 2, 0) === tag;
    }
    // The initial edge can fill the whole bank, with zero padding.
    // It must agree with a transfer that fixed the height exactly.
    if (j.readingEnd > regions[0].body.readingStart || !text.startsWith("(") || !text.endsWith(")")) return false;
    const args = text.slice(1,-1).split(", ");
    return args.length === Number(width)+1 && args[0] === tag && args.every(copyOperand) &&
      args.slice(height+1).every(x => x === "0");
  }) && exact;
}

// An internal return may precede the loop on the other arm of
// the same conditional. At the loop back edge, resume that return
// only if its target is the instruction after the original call.
function imageLoopReturn(model, slots, step, budget) {
  const rows = model.a.formal.certificate.rows;
  let loop = false;
  for (let i = step-2; i > 0 && i >= step-8192 && budget.left-- > 0; i--) {
    if (rows[i].pc === rows[step].pc) return null;
    if (!loop && slots.pushedEdge(step-1, rows[i])) loop = true;
    if (!loop || rows[i].opcode !== 0x56) continue;
    const branch = slots.otherSuccessor(i+1);
    if (branch === null || rows[branch].opcode !== 0x57) continue;
    const src = slots.producer(i, 0, budget);
    if (src === undefined || !pushes(model.sites[model.pcIndex.get(rows[src].pc)], rows[step].pc)) continue;
    for (let j = src+1; j < branch && j <= src+16; j++) {
      if (rows[j-1].pc + rows[j-1].width !== rows[j].pc) break;
      if (rows[j].opcode === 0x56 && rows[j].pc+1 === rows[step].pc &&
          slots.pushedEdge(j, rows[j+1])) return i;
      if (rows[j].opcode === 0x56 || rows[j].opcode === 0x57) break;
    }
  }
  return null;
}

// The first arm of a conditional can jump to a return site, followed
// in the certificate by the second arm at the original fallthrough.
// Recover that edge only after proving the other return's actual target.
function imagePrevious(model, slots, step, budget) {
  const i = slots.predecessor(step, budget);
  const rows = model.a.formal.certificate.rows;
  if (i !== null || rows[step].opcode !== 0x5b || budget.left <= 0) return i;
  // A target can also be moved by SWAP and POP before its JUMPI.
  // Follow only the straight-line fallthrough ending at this exit.
  if ([0xfd,0xfe].includes(rows[step-1].opcode)) {
    for (let j = step-2; j > 0 && j >= step-192 && budget.left-- > 0; j--) {
      const row = rows[j];
      if (row.pc+row.width !== rows[j+1].pc || [0,0x56,0xf3,0xfd,0xfe,0xff].includes(row.opcode)) break;
      if (row.opcode === 0x57) {
        const target = slots.word(slots.producer(j,0,budget),budget);
        return target === BigInt(rows[step].pc) ? j : null;
      }
    }
    return null;
  }
  if (rows[step-1].opcode !== 0x56 || (budget.nested ?? 0) >= 8) return null;
  budget.nested = (budget.nested ?? 0) + 1;
  const origin = slots.producer(step-1, 0, budget, (j,b) => imagePrevious(model,slots,j,b));
  budget.nested--;
  const pc = slots.word(origin,budget);
  if (pc === BigInt(rows[step].pc)) return step-1;
  if (pc === undefined || model.sites[model.pcIndex.get(Number(pc))]?.bytes !== "0x5b") return null;
  for (let j = step-2; j > 0 && j >= step-32; j--) {
    const row = rows[j];
    if (row.opcode === 0x57 && row.pc+1 === rows[step].pc && slots.pushedEdge(j,rows[j+1])) return j;
    if (row.pc+row.width !== rows[j+1].pc || row.opcode === 0x56) break;
  }
  return imageLoopReturn(model, slots, step, budget);
}

// Cross a helper boundary at the exact result slot. Values can be
// named in the declaration or returned directly by one of its arms.
function imageReturned(visible, local, arg, caller, source, literal) {
  const {def, use} = caller;
  const b = def.body;
  const slot = local.slot ? 0 : imageSlot(local.names, arg);
  const count = imageArity(local.names);
  let token = literal;
  const body = decoder.decode(visible.subarray(b.readingStart,b.readingEnd));
  const lines = body.split("\n").map(line => line.trim());
  if (!token) {
    if (!source || source.precision !== "direct" || source.readingEnd - source.readingStart > 4096) return false;
    const text = decoder.decode(visible.subarray(source.readingStart,source.readingEnd));
    if (source.readingStart >= b.readingStart && source.readingEnd <= b.readingEnd) {
      const start = visible.lastIndexOf(10,source.readingStart-1)+1;
      token = /^ *let (x\d+) = $/.exec(decoder.decode(visible.subarray(start,source.readingStart)))?.[1] || text;
    } else if (source.readingStart >= use.readingStart && source.readingEnd <= use.readingEnd && /^x\d+$/.test(text)) {
      const prefix = decoder.decode(visible.subarray(use.readingStart, source.readingStart));
      token = "x" + (prefix.split(", ").length - 1);
    } else return false;
  }
  for (const [i,line] of lines.entries()) {
    if (i+1 < lines.length && !lines[i+1].startsWith("}")) continue;
    const out = imageProjection(line,count,slot);
    if (out === token || /^x\d+$/.test(out) && lines.includes("let " + out + " = " + token + ";")) return true;
  }
  return false;
}

// Forwarding can hide the MLOAD of a just-stored helper result.
// Require both paid checkpoints, the same physical address, and an
// uninterrupted stack-only interval before following the stored word.
function imageReload(model, expression, caller, read, slots, budget) {
  const rows = model.a.formal.certificate.rows;
  const owner = model.occurrences.get(read + ".resource");
  // The paid overlay may be in the declaration or at the call site.
  const b = caller?.def.body;
  if (!owner || !((b && owner.start >= b.start && owner.end <= b.end) ||
      owner.readingStart <= expression.readingStart && expression.readingStart < owner.readingEnd)) return;
  const {full} = expression;
  const price = decoder.decode(full.subarray(owner.start, owner.end));
  const address = /^memory\(3, (\d+), 32, 0\)$/.exec(price)?.[1];
  if (!address || address.length > 78) return;
  const at = i => slots.word(slots.producer(i, 0, budget), budget) === BigInt(address);
  if (!at(read)) return;
  for (let j = read; j >= 0 && j >= read-64; j--) {
    const row = rows[j], paid = model.occurrences.get(j + ".resource");
    if (paid?.step !== j || paid.role !== "resource" || paid.precision !== "direct" ||
        paid.readingStart !== owner.readingStart || paid.readingEnd !== owner.readingEnd) return;
    if (j === read) continue;
    if (row.pc + row.width !== rows[j+1].pc) return;
    if (row.opcode === 0x52) {
      if (decoder.decode(full.subarray(paid.start, paid.end)) === price && at(j))
        return slots.producer(j, 1, budget);
      return;
    }
    if (row.opcode !== 0x50 && (row.opcode < 0x5f || row.opcode > 0x9f)) return;
  }
}

// A join can carry several identical folded literals. Bind the printed
// result to the slot on entry to the continuation, even in that case.
function imageJoinedSlot(model, expression, local, name, trace) {
  if (!local.plain || !local.rhs.startsWith("if ")) return false;
  const {visible} = expression;
  let p = local.end+1, depth = 1;
  while (p < expression.readingStart && depth) {
    const end = visible.indexOf(10,p);
    if (end < p) return false;
    while (p < end && visible[p] === 32) p++;
    if (visible[p] === 125) depth--;
    if (visible[end-1] === 123) depth++;
    p = end+1;
  }
  if (depth || visible[p-2] !== 59) return false;
  const end = visible.indexOf(10,p);
  const target = local.slot ? 0 : imageSlot(local.names,name);
  let hit = false;
  trace((step, slot) => {
    if (model.a.formal.certificate.rows[step].opcode !== 0x5b) return true;
    const paid = model.occurrences.get(step + ".resource");
    if (!paid || paid.readingStart < p || paid.readingStart >= end) return true;
    hit = paid.step === step && paid.role === "resource" && paid.precision === "direct" && slot === target;
    return false;
  });
  return hit;
}

// If folding removed the value link, prove a closed value or cross
// one checked identity into the exact declaration that supplied it.
function imageFolded(model, expression, loc, k, arg, local, i, slots, budget, prior) {
  const {visible,readingStart} = expression;
  const rows = model.a.formal.certificate.rows;
  const from = (j,n) => slots.producer(j,n,budget,prior);
  const number = j => slots.word(j,budget);
  const input = (j,n) => number(from(j,n));
  const word = n => n < 65536n ? String(n) : "0x" + n.toString(16);
  const value = j => {
    const source = model.occurrences.get(j + ".value");
    if (source && source.step === j && source.role === "value" && source.precision === "direct" &&
        source.origins[0]?.pc === rows[j].pc && source.origins[0].kind === "operation") return source;
  };
  const paid = j => {
    const p = model.occurrences.get(j + ".resource");
    return p && p.step === j && p.role === "resource" && p.precision === "direct" &&
      p.origins[0]?.kind === "gas-checkpoint" && p.origins[0].pc === rows[j].pc &&
      rows[j].gas === model.hir[rows[j].pc].baseGas;
  };
  const text = m => decoder.decode(visible.subarray(m.readingStart,m.readingEnd));
  const join = () => imageJoinedSlot(model, expression, local, arg,
    visit => slots.producer(loc.step,k,budget,(step,b,n) => visit(step,n) ? prior(step,b,n) : null));
  const direct = value(i);
  if (direct) return matches(i,text(direct),direct.readingStart);
  if (!paid(i)) return false;
  const owner = model.occurrences.get(i + ".resource");
  const n = number(i);
  if (n !== undefined) {
    if (!join()) return false;
    const token = word(n);
    if (owner.readingStart === local.end-local.rhs.length) {
      // The price covers the selection itself, so the constant must
      // be present at this very position in both returned tuples.
      const lines = text(owner).split("\n").map(s => s.trim());
      const split = lines.indexOf("} else {");
      const at = local.slot ? 0 : imageSlot(local.names,arg);
      const count = imageArity(local.names);
      return lines[0] === local.rhs && lines.at(-1) === "}" && split > 1 &&
        [lines[split-1],lines.at(-2)].every(line => imageProjection(line,count,at) === token);
    }
    return imageAlias(visible,readingStart,arg,token,{readingStart:-1});
  }

  function identity(j) {
    const op = rows[j]?.opcode;
    if (![1,2,4,0x1b,0x1c].includes(op) || !paid(j)) return;
    if (op === 4) return input(j,1) === 1n ? from(j,0) : undefined;
    if (op === 0x1b || op === 0x1c) return input(j,0) === 0n ? from(j,1) : undefined;
    for (const slot of [0,1]) if (input(j,slot) === (op === 1 ? 0n : 1n)) return from(j,1-slot);
  }

  // Check the constants and the names in the small source expression.
  function matches(j, term, at, depth = 0) {
    if (j === undefined || depth > 6) return false;
    if (/^\d/.test(term) && copyOperand(term)) return number(j) === BigInt(term);
    if (/^x\d+$/.test(term)) {
      const decl = imageLocal(visible,at,term);
      if (!decl) return false;
      if (!value(j)) j = identity(j);
      if (j === undefined) return false;
      const m = value(j);
      if (!m) return false;
      const call = imageCaller(decl, model.functions);
      return call ? imageReturned(visible,decl,term,call,m) :
        text(m) === term || imageActual(model,j,expression) === term && decl.end === m.readingEnd+1;
    }
    const m = value(j);
    if (!m || text(m) !== term) return false;
    const check = (k,s) => matches(from(j,k),s,m.readingStart,depth+1);
    const op = rows[j].opcode;
    const head = /^abi\.head\((0|[1-9]\d*)\)$/.exec(term);
    if (head) return op === 0x35 && input(j,0) === 4n + 32n*BigInt(head[1]);
    const load = /^unpack_bytes<uint256>\(slice_zero_padded\(buffer, (x\d+|\(.+\)), 32\)\)$/.exec(term);
    if (load) return op === 0x51 && check(0,load[1]);
    const storage = /^evm\.sload\((.+)\)$/.exec(term);
    if (storage) return op === 0x54 && check(0,storage[1]);
    if (!term.startsWith("(") || !term.endsWith(")")) return false;
    let d = 0;
    for (let t = 1; t < term.length-1; t++) {
      if (term[t] === "(") d++;
      else if (term[t] === ")" && --d < 0) return false;
      if (!d && term[t] === " ") return ({"+":1,"*":2,"%":6})[term[t+1]] === op && term[t+2] === " " &&
        check(0,term.slice(1,t)) && check(1,term.slice(t+3,-1));
    }
    return false;
  }

  const masked = rows[i].opcode === 0x16;
  const left = masked && number(from(i,0)) !== undefined;
  const j = masked ? from(i,left ? 1 : 0) : identity(i);
  if (j === undefined) return false;
  const source = value(j), name = imageActual(model,j,expression);
  if (!source || !name || source.readingEnd-source.readingStart > 512 ||
      !matches(j,text(source),source.readingStart)) return false;
  if (name === arg ? local.end !== source.readingEnd+1 : !imageAlias(visible,readingStart,arg,name,source)) return false;
  // Keep the caller's result, even if a particular arm or the
  // first pass through a loop happens to return an earlier local.
  if (visible[owner.readingStart] === 123 &&
      (local.rhs !== "{" || owner.readingStart !== local.end-1)) return false;
  if (rows[i].opcode === 2) {
    // Multiplication by one survives in the overflow check. Its
    // quotient uses the merged name for both operands.
    for (let r = i+1; r < loc.step && r <= i+32; r++) {
      if (rows[r].opcode !== 4) continue;
      const v = value(r);
      return !!v && owner.readingStart <= v.readingStart && v.readingEnd <= owner.readingEnd &&
        text(v) === "(" + arg + " / " + arg + ")" && from(r,0) === i && from(r,1) === j;
    }
    return false;
  }
  if (!masked) return true;

  // For a low-bit mask, either a remainder proves the whole range
  // or a checked unsigned comparison rejects the high values.
  const maskSlot = from(i,left ? 0 : 1);
  const mask = number(maskSlot);
  if (!mask || (mask & (mask+1n)) !== 0n) return false;
  const mod = /^\((\d+) \+ \(x\d+ % (\d+)\)\)$/.exec(text(source));
  if (mod) return BigInt(mod[1]) + BigInt(mod[2]) <= mask+1n;
  const branch = slots.otherSuccessor(i);
  // A decoder can reject every word that changes under the mask,
  // then return the checked pair in one of two orders. Keep the
  // selected arm and both physical checks, even for a shared decoder.
  if (branch === null && rows[j].opcode === 0x51 && local.plain &&
      local.rhs.startsWith("if ") && imageArity(local.names) === 2) {
    const slot = imageSlot(local.names, arg);
    if (owner.readingStart <= local.end || owner.readingStart-local.end > 512) return false;
    const pair = decoder.decode(visible.subarray(local.end+1, owner.readingStart)).split("\n").map(s => s.trim());
    const order = /^\((x\d+), (x\d+)\)$/.exec(pair[0]);
    if (pair.length !== 5 || !order || order[1] === order[2] || pair[1] !== "} else {" || pair[3] !== "};" ||
        pair[2] !== "(" + order[2] + ", " + order[1] + ")") return false;
    // The tuple itself owns a charge at the transfer. Follow only
    // the predecessor that delivered this slot to the continuation.
    let entry, arm;
    const selected = slots.producer(i, left ? 1 : 0, budget, (step,b,n) => {
      const p = prior(step, b, n);
      if (p !== null && n === slot && rows[step].opcode === 0x5b && paid(p)) {
        const r = model.occurrences.get(p + ".resource");
        if (local.end < r.readingStart && r.readingEnd <= owner.readingStart &&
            model.occurrences.get(step + ".resource")?.readingStart === owner.readingStart) {
          entry = step;
          arm = text(r);
        }
      }
      return p;
    });
    if (selected !== j || entry === undefined || arm !== pair[0] && arm !== pair[2]) return false;
    const width = (mask+1n).toString(2).length-1;
    // Recheck the two inputs at the join. The nearest conditional
    // on each backward path must have tested that very load.
    return [0,1].every(n => {
      let guard, pass;
      const src = slots.producer(entry, n, budget, (step,b,d) => {
        const p = prior(step, b, d);
        if (p !== null && rows[p].opcode === 0x57) {
          guard = p;
          pass = step;
        }
        return p;
      });
      const printed = imageProjection(arm, 2, n);
      if (src === undefined || rows[src].opcode !== 0x51 || n === slot && src !== j ||
          imageActual(model, src, expression) !== printed || guard === undefined || guard <= src ||
          guard-src > 24 || pass-guard > 24 || rows[guard].gas !== 10 ||
          !slots.pushedEdge(guard, rows[pass]) || rows[pass-1].opcode !== 0xfd) return false;
      const read = value(src);
      if (!read || !matches(src, text(read), read.readingStart) ||
          imageLocal(visible, local.end, printed)?.end !== read.readingEnd+1) return false;
      for (let t = guard; t < pass-1; t++) {
        if (rows[t].pc + rows[t].width !== rows[t+1].pc ||
            t !== guard && (rows[t].opcode < 0x5f || rows[t].opcode > 0x9f)) return false;
      }
      const test = model.occurrences.get(guard + ".statement");
      const cast = "cast<uint" + width + ">(" + printed + ")";
      if (test?.step !== guard || test.role !== "statement" || test.precision !== "direct" ||
          test.origins[0]?.pc !== rows[guard].pc || test.origins[0].kind !== "operation" ||
          !castTest(visible, test, printed, cast)) return false;
      const eq = from(guard, 1);
      if (rows[eq]?.opcode !== 0x14 || !paid(eq)) return false;
      const a = from(eq, 0), c = from(eq, 1);
      const and = a === src ? c : c === src ? a : undefined;
      if (rows[and]?.opcode !== 0x16 || !paid(and)) return false;
      const field = value(and);
      return !!field && text(field) === cast && field.readingEnd === test.readingEnd-1 &&
        field.end === test.end-1 &&
        [0,1].some(t => from(and, t) === src && input(and, 1-t) === mask);
    });
  }
  if (branch === null || rows[branch].opcode !== 0x57 || rows[branch].pc+1 !== rows[i].pc ||
      !slots.pushedEdge(branch,rows[branch+1]) || rows[i-1].opcode !== 0xfd || !join()) return false;
  const test = model.occurrences.get(branch + ".statement");
  const gt = from(branch,1);
  return test?.role === "statement" && test.step === branch && test.precision === "direct" &&
    test.origins[0]?.pc === rows[branch].pc && test.origins[0].kind === "operation" &&
    text(test) === "(" + name + " > " + word(mask) + ")" && rows[gt]?.opcode === 0x11 &&
    from(gt,0) === j && from(gt,1) === maskSlot;
}

function imageInput(model, expression, loc, k, arg, slots, budget) {
  const {visible,readingStart} = expression;
  const local = imageLocal(visible,readingStart,arg);
  if (!local) return false;
  const cert = model.a.formal.certificate;
  const region = !local.plain && Array.isArray(cert.regions) &&
    cert.regions.find(r => r?.body && r.body.start <= loc.start && loc.end <= r.body.end);
  let register;
  const from = (step,b,slot) => {
    if (step === region?.step) {
      register = slot;
      return null;
    }
    return imagePrevious(model, slots, step, b);
  };
  let i = slots.producer(loc.step,k,budget,from);
  if (expression.dynamic && k === 1) {
    if (i === undefined || !imageDynamic(model, i, expression)) return false;
    i = slots.producer(i-8,0,budget,from);
  }
  if (register !== undefined) return imageRegister(model,region,register,arg,local,visible);
  if (i === undefined) return false;
  const caller = imageCaller(local,model.functions);
  if (cert.rows[i].opcode === 0x51 && !model.occurrences.get(i + ".value")) {
    i = imageReload(model, expression, caller, i, slots, budget);
    if (i === undefined) return false;
  }
  const op = cert.rows[i].opcode;
  const source = model.occurrences.get(i + ".value");
  if (op >= 0x5f && op <= 0x7f) {
    // A literal can populate one slot of an actual branch result.
    // Never accept an arbitrary in-scope name in place of a PUSH.
    const n = slots.word(i,budget);
    if (n === undefined) return false;
    const token = n < 65536n ? String(n) : "0x" + n.toString(16);
    if (caller) return imageReturned(visible, local, arg, caller, source, token);
    return (local.rhs.endsWith("{") || !local.slot && !local.plain && local.rhs.startsWith("(")) &&
      imageAlias(visible, readingStart, arg, token, source ?? {readingStart:-1});
  }
  const actual = imageActual(model,i,expression);
  if (actual) return actual === arg || imageAlias(visible,readingStart,arg,actual,source);
  const token = source?.precision === "direct" && source.readingEnd - source.readingStart <= 4096 &&
    decoder.decode(visible.subarray(source.readingStart,source.readingEnd));
  if (token === arg && source.origins[0]?.pc === cert.rows[i].pc && source.origins[0].kind === "operation") return true;
  if (caller) return imageReturned(visible, local, arg, caller, source);
  const derived = () => imageFolded(model, expression, loc, k, arg, local, i, slots, budget, from);
  if (source) return token && imageAlias(visible, readingStart, arg, token, source,
    {left:64, seen:new Set(), functions:model.functions, terminal:derived});
  return derived();
}

function imageCalculationAt(model, loc, expression, end, slots) {
  if (!loc || loc.step >= end || loc.precision !== "direct" || loc.origins.length !== 1 ||
      loc.start !== expression.start || loc.end !== loc.start + expression.text.length ||
      loc.readingStart !== expression.readingStart || loc.readingEnd !== loc.readingStart + expression.text.length ||
      model.occurrences.get(loc.step + ".value") !== loc) return false;
  const row = model.a.formal.certificate.rows[loc.step];
  const {a,op,b} = expression;
  const opcode = {"+":1,"*":2,"-":3,"/":4,"%":6,signextend:11,byte:26,"&":22,"|":23,"^":24,"<<":27,">>":28}[op];
  const gas = [2,4,6,11].includes(row.opcode) ? 5 : 3;
  if (row.width !== 1 || row.gas !== gas || gas !== model.hir[row.pc].baseGas ||
      loc.origins[0].pc !== row.pc || loc.origins[0].kind !== "operation" ||
      loc.origins[0].start !== row.pc || loc.origins[0].end !== row.pc + 1) return false;
  // A negative addend may be displayed as subtraction. Dividing by
  // an exact power of two may be displayed as a logical right shift.
  const negated = op === "-" && row.opcode === 1;
  const divided = op === ">>" && row.opcode === 4;
  if (row.opcode !== opcode && !negated && !divided) return false;
  if ((negated || divided) && b.startsWith("x")) return false;
  const pair = swap => [a,b].every((arg,k) => {
    const fuel = {left:65536};
    const slot = swap ? 1-k : k;
    if (arg.startsWith("x")) return imageInput(model, expression, loc, slot, arg, slots, fuel);
    const i = slots.producer(loc.step,slot,fuel);
    const raw = imageConstant(model, i, fuel, slots, expression.visible);
    if (raw === undefined) return false;
    const n = BigInt(arg);
    if (k === 1 && negated) return raw === BigInt.asUintN(256, -n);
    if (k === 1 && divided) return n < 256n && raw === (1n << n);
    return raw === n;
  });
  // ADD can place the encoded negative constant on either side.
  return pair(row.opcode === 0x1b || row.opcode === 0x1c) || (negated && pair(true));
}

// An overlay can consume the last byte result in place of an immediate
// install. Its final price belongs to the write itself. MCOPY still
// reads buffer, so it must retain the separate installation.
function imageWrite(full, visible, metered, start, first, output, conflict, binding, def) {
  const last = visible.indexOf(10, first) - 1;
  requireField(last > first && visible[last] === 59, conflict);
  const text = decoder.decode(visible.subarray(first, last));
  const write = /^buffer = overlay\((x\d+), (\w+), (.+)\)$/.exec(text);
  requireField(write && write[1] === output && copyOperand(write[2]), conflict);
  const copy = /^slice_zero_padded\(evm\.calldata\(\), (\w+|\(\w+ \+ \w+\)), (\w+)\)$/.exec(write[3]);
  const store = /^pack_bytes<uint(8|256)>\((.+)\)$/.exec(write[3]);
  const shift = store?.[1] === "256" && /^evm\.sar\((0x[\da-f]+|\d+), (x\d+)\)$/.exec(store[2]);
  // StoreBytes.encode may compact constants as a complement or shift.
  const value = store && /^(?:evm\.not\((\w+)\)|\((\w+) << (0|[1-9]\d{0,2})\))$/.exec(store[2]);
  const expression = !value && imageCalculation(copy?.[1] || store?.[2], !!copy);
  requireField(copy ? (copyOperand(copy[1]) || expression) && copyOperand(copy[2]) :
    store && (shift || expression || copyOperand(store[2]) || (value && copyOperand(value[1] ?? value[2]) &&
      (value[3] === undefined || Number(value[3]) < 256))), conflict);
  requireField(imageWords(write[2] + ", " + write[3], output), conflict);
  const opcode = copy ? 0x37 : store[1] === "8" ? 0x53 : 0x52;
  const size = copy ? imageDecimal(copy[2]) : opcode === 0x53 ? "1" : "32";
  const {prices, end} = imageMeter(metered, start, first, last, conflict);
  const quote = memoryCharge.exec(prices.at(-1).fee);
  requireField(quote && quote[3] === (copy ? "3" : "0") &&
    imageOffset(visible, first, write[2], quote[1], binding, def) &&
    (size === quote[2] || copy && imageOffset(visible, first, copy[2], quote[2], binding, def)), conflict);
  if (expression) {
    const at = text.lastIndexOf(expression.text);
    Object.assign(expression, {full, visible, def, binding});
    expression.start = end + at;
    expression.readingStart = first + at;
  }
  if (shift) {
    requireField(prices.length >= 3 && copyOperand(shift[1]) &&
      /^ *let \((x\d+), x\d+\) = $/.exec(binding)?.[1] === shift[2], conflict);
    const at = text.indexOf(shift[0]);
    // The last token belongs to MSTORE. All preceding prices have
    // consecutive resource links, checked separately by checkImageWrites.
    prices.at(-2).storedShift = {count:prices.length - 1, amount:shift[1],
      start:end + at, readingStart:first + at, width:shift[0].length};
  }
  requireField(decoder.decode(full.subarray(end, end + text.length + 2)) === text + ";\n", conflict);
  const updates = (metered.updates ??= new Map());
  requireField(!updates.has(first), conflict);
  updates.set(first, {prices, opcode, start:end, end:end + text.length, readingEnd:last,
    expression, pack:store && text.indexOf(write[3])});
}

// The two word results can be returned in either order. Follow the
// stack arguments of this exit to the exact producers in its helper.
function checkImageExits(exits, body, rows, model, slots, conflict) {
  for (const loc of body) {
    if (loc.role !== "statement") continue;
    const exit = exits.get(loc.readingStart);
    if (!exit) continue;
    const row = rows[loc.step];
    requireField(row.opcode === exit.opcode && loc.start === exit.start &&
      loc.end === exit.end && loc.readingEnd === exit.readingEnd &&
      loc.precision === "direct" && loc.origins.length === 1 &&
      loc.origins[0].pc === row.pc && loc.origins[0].kind === "operation", conflict);
    for (const [index, word] of exit.words.entries()) {
      const step = slots.producer(loc.step, index);
      const source = model.occurrences.get(step + ".value");
      requireField(step < loc.step && source?.role === "value" && source.step === step &&
        source.precision === "direct" && source.origins.length === 1 &&
        source.origins[0].pc === rows[step].pc && source.origins[0].kind === "operation" &&
        source.readingStart === word.start && source.readingEnd === word.end, conflict);
    }
    exits.delete(loc.readingStart);
  }
  requireField(exits.size === 0, conflict);
}

function checkImageWrites(updates, body, {rows, regions}, model, exits) {
  if (!updates && !exits) return;
  const conflict = "缓冲区写入、费用与来源位置不一致。";
  const {occurrences} = model;
  const links = sourceSlots(model, ok => requireField(ok, conflict));
  if (exits) checkImageExits(exits, body, rows, model, links, conflict);
  if (!updates) return;
  const needed = new Map();
  for (const {expression} of updates.values()) if (expression) needed.set(expression.start, null);
  if (needed.size) for (const loc of body) {
    if (loc.role !== "value" || !needed.has(loc.start)) continue;
    requireField(!needed.get(loc.start), conflict);
    needed.set(loc.start, loc);
  }
  let left = updates.size;
  for (const loc of body) {
    if (loc.role !== "statement") continue;
    const write = updates.get(loc.readingStart);
    if (!write) continue;
    const {prices, opcode, start, end, readingEnd, expression} = write;
    if (expression) requireField(imageCalculationAt(model, needed.get(expression.start), expression, loc.step, links), conflict);
    const row = rows[loc.step];
    const first = loc.step + 1 - prices.length;
    // The memory charge can have its own gas-checkpoint occurrence
    // alongside the statement. Both must refer to this exact step.
    const explicit = occurrences.get(loc.step + ".resource");
    if (explicit) requireField((opcode === 0x52 || opcode === 0x53) &&
      Array.isArray(regions) && regions.length && loc.precision === "direct" &&
      explicit.role === "resource" && explicit.precision === "direct" &&
      explicit.step === loc.step && explicit.end === prices.at(-1).end, conflict);
    requireField(!write.seen && loc.start === start && loc.end === end && loc.readingEnd === readingEnd &&
      row.opcode === opcode && structuredCharge(row, prices.at(-1).fee) && loc.origins.length === 1 &&
      loc.origins[0].pc === row.pc && loc.origins[0].kind === "operation" &&
      prices.every((p,i) => p.step === (!explicit && i + 1 === prices.length ? undefined : first + i)), conflict);
    write.seen = true;
    left--;
  }
  // A forwarded memory word can retain the writer as the value
  // of the packed bytes. The final fee then belongs to the removed
  // load of that very word. Require the full paid range in this case.
  if (left) for (const [at,w] of updates) {
    if (w.seen) continue;
    const {prices, opcode, start, end, readingEnd, pack} = w;
    const first = prices[0].step, last = prices.at(-1).step;
    const fee = prices.at(-1).fee;
    requireField(opcode === 0x52 && pack && !w.expression && nat(first) && nat(last) &&
      rows[last].opcode === 0x51 && prices.every((p,i) => p.step === first+i), conflict);
    const writers = prices.filter(p => p.fee === fee && rows[p.step].opcode === opcode);
    const step = writers[0]?.step, loc = occurrences.get(step + ".value");
    requireField(writers.length === 1 && loc?.step === step && loc.role === "value" &&
      loc.precision === "direct" && loc.start === start + pack && loc.end === end - 1 &&
      loc.readingStart === at + pack && loc.readingEnd === readingEnd - 1 &&
      loc.origins.length === 1 && loc.origins[0].kind === "byte-writer" &&
      loc.origins[0].pc === rows[step].pc && structuredCharge(rows[step], fee), conflict);
    left--;
  }
  requireField(!left, conflict);
}

// A helper can return a terminal slice and a different buffer to
// install. The slice consumes the first three slots. Its charge fixes
// which of the two words is the offset and which is the size.
function terminalImage(def, use, line, full, visible, metered) {
  const names = /^ *let \(([^)]+)\) = $/.exec(line)?.[1];
  const bound = names && offsetSlots(names, true);
  if (bound?.length !== 4 || bound.includes("_")) return false;
  const [payload, a, b, installed] = bound;
  const indent = /^ */.exec(line)[0];
  const gap = ";\n" + indent + "buffer = " + installed + ";\n" + indent;
  const at = use.readingEnd + gap.length, start = use.end + gap.length;
  const nextLine = (view, pos) => {
    const end = view.indexOf(10, pos);
    return decoder.decode(view.subarray(pos, end < 0 ? view.length : end));
  };
  const tail = nextLine(visible, at);
  const exit = /^(?:return|revert) slice_zero_padded\((x\d+), (x\d+), (x\d+)\)$/.exec(tail);
  if (!exit || exit[1] !== payload || !(exit[2] === a && exit[3] === b || exit[2] === b && exit[3] === a))
    return false;
  const text = nextLine(full, start);
  const fee = "memory(0, " + exit[2] + ", " + exit[3] + ", 0)";
  const suffix = fee + ") " + tail;
  const price = metered.charges.get(start + text.length - suffix.length);
  if (!text.endsWith(suffix) || price?.fee !== fee || price.readingStart !== at) return false;

  // The private byte image used by the slice is a later version of
  // the returned buffer. Check both names in the actual declaration.
  const body = visible.subarray(def.body.readingStart, def.body.readingEnd);
  const end = body.lastIndexOf(10) + 1;
  const tuple = /^ *\(([^)]+)\)$/.exec(nextLine(body, end))?.[1];
  const outputs = tuple && offsetSlots(tuple, false);
  if (outputs?.length !== 4 || new Set(outputs).size !== 4) return false;
  const base = imageLocal(body, end, outputs[3]);
  const bytes = imageLocal(body, end, outputs[0]);
  const consistent = base?.plain && base.slot && base.rhs.startsWith("overlay(") &&
    bytes?.plain && bytes.slot && bytes.end > base.end &&
    /^(?:overlay\()+(x\d+), /.exec(bytes.rhs)?.[1] === outputs[3];
  if (!consistent) return false;
  const words = [];
  for (const name of [exit[2], exit[3]]) {
    const word = imageLocal(body, end, outputs[bound.indexOf(name)]);
    if (!word?.plain || !word.slot || word.end <= bytes.end) return false;
    const past = def.body.readingStart + word.end;
    words.push({start:past - word.rhs.length, end:past - 1});
  }
  const exits = metered.imageExits ??= new Map();
  if (exits.has(at)) return false;
  const past = start + text.length;
  exits.set(at, {words, opcode:tail.startsWith("return ") ? 0xf3 : 0xfd,
    start:past - tail.length, end:past, readingEnd:at + tail.length});
  return true;
}

// Images.forward replaces the installation between two calls with a
// priced byte argument. Check each adjacent pair in the message, never
// a local with the same number in a different arm or a declaration.
function imageCalls(calls, defs, full, visible, metered, conflict) {
  const prefix = (bytes, at) => decoder.decode(bytes.subarray(bytes.lastIndexOf(10, at - 1) + 1, at));
  const follows = (bytes, at, suffix) => decoder.decode(bytes.subarray(at, at + suffix.length)) === suffix;
  for (const [i, {id, use, image}] of calls.entries()) {
    const next = calls[i + 1]?.image;
    const def = defs[id];
    const tuple = imageTuple.test(def.header);
    if (!image && !next && !tuple) continue;
    const line = prefix(visible, use.readingStart);
    const indent = /^ */.exec(line)[0];
    const gap = ";\n" + indent;
    const write = tuple && !next && follows(full, use.end, gap + "@gas(") &&
      follows(visible, use.readingEnd, gap + "buffer = ");
    // A plain named tuple must still be installed when no handoff
    // follows. Keep legacy discard patterns outside this new path.
    if (!image && !next && !write && (!def.buffered || !/^ *let \([x\d., ]+\) = $/.test(line))) continue;
    requireField(line === prefix(full, use.start), conflict);
    const output = imageResult(def.header, line, conflict);
    requireField(!next || next === output, conflict);
    const suffix = output && !next && !write ? gap + "buffer = " + output + ";\n" : ";\n";
    requireField(follows(full, use.end, suffix) && follows(visible, use.readingEnd, suffix), conflict);
    if (def.header.endsWith(" -> (bytes, uint256, uint256, bytes) {"))
      requireField(!next && !write && terminalImage(def, use, line, full, visible, metered), conflict);
    if (write) imageWrite(full, visible, metered, use.end + gap.length,
      use.readingEnd + gap.length, output, conflict, line, def);
    if (!image && (!def.buffered || (!next && !write))) continue;

    // Check the first argument of both calls. Only the incoming local
    // requires a price. A plain buffer can also be passed unpriced.
    const head = ("f" + id + "(").length;
    const first = use.readingStart + head;
    const args = decoder.decode(visible.subarray(first, use.readingEnd));
    const start = use.start + head;
    if (!image && use.end - start === args.length) {
      requireField(follows(full, start, args), conflict);
      continue;
    }
    const {prices, end} = imageMeter(metered, start, first, first + (image || "buffer").length, conflict);
    requireField(follows(full, start, "@gas(") && decoder.decode(full.subarray(end, use.end)) === args, conflict);
    (metered.imageFees ??= []).push({def, use, args, prices});
    if (!image) continue;
    const prior = calls[i - 1];
    requireField(prior && prior.use.end + 2 + line.length === use.start &&
      prior.use.readingEnd + 2 + line.length === use.readingStart &&
      prefix(full, prior.use.start).startsWith(indent + "let (") &&
      imageWords(args.slice(image.length), image), conflict);
    if (!def.images) {
      // The receiver must use its private argument. Exclude ambient
      // buffer accesses, nested calls and frame operations.
      const b = def.body;
      const body = decoder.decode(visible.subarray(b.readingStart, b.readingEnd)).replace(/"[^"\n]*"/g, '""');
      const native = /\bevm\.(?!(?:addmod|mulmod|exp|not|byte|clz|sdiv|smod|sar|slt|sgt|signextend|iszero|keccak256)\b)/;
      requireField(!def.composed && !native.test(body) &&
        !/\b(?:buffer|stop|return|revert|invalid|resource|abi\.(?:head|field|element))\b/.test(body), conflict);
      def.images = new Map();
    }
    def.images.set(use, prior.id);
  }
}

// A single fee can be wholly represented by the first operation in
// the declaration. Match that location only if each expanded invocation
// has exactly one such step. Shared prefixes use priceOrder's call order.
function firstImageSteps(model, def) {
  const b = def.body;
  const calls = paymentWindows(model.functions).find(d => d.body === b)?.calls;
  const steps = [];
  let first = b.end;
  for (const loc of model.a.mapping) {
    if (loc.start < b.start || loc.start > first || loc.end > b.end ||
        !loc.origins.some(o => o.kind === "operation")) continue;
    if (loc.start < first) {
      first = loc.start;
      steps.length = 0;
    }
    steps.push(loc.step);
  }
  const result = new Map();
  if (steps.length === calls?.length && new Set(steps).size === steps.length) {
    steps.sort((a,b) => a - b);
    calls.forEach((use,i) => result.set(use.end, steps[i]));
  }
  return result;
}

// A trailing fee can be the first value or statement of the callee
// (or its shared prefix). It has a body link instead of a resource.
// For a plain word access, resolve a formal offset at this call.
function checkImagePrices(model, rows, visible, imageFees) {
  const conflict = "资源检查点与证书行不一致。";
  const access = /^(?:overlay|unpack_bytes<uint256>\(slice_zero_padded)\(x\d+, (\w+), /;
  const entries = new Map();
  for (const {def, use, args, prices} of imageFees ?? []) {
    const owner = model.functions[def.composed?.callee ?? def.id];
    requireField(owner, conflict);
    let first = prices[0].step;
    if (first === undefined && prices.length === 1) {
      if (!entries.has(owner)) entries.set(owner, firstImageSteps(model, owner));
      first = entries.get(owner).get(use.end - Number(owner !== def));
    }
    requireField(nat(first) && prices.every((price, i) => {
      const step = first + i;
      if (price.step !== undefined) return price.step === step;
      if (i + 1 !== prices.length || !rows[step] || !structuredCharge(rows[step], price.fee)) return false;
      const loc = model.occurrences.get(step + ".value") ?? model.occurrences.get(step + ".statement");
      const b = owner.body;
      // A word load can be forwarded as the first argument after
      // the image. The exact paid address and both use spans matter.
      if (loc && owner === def && rows[step].opcode === 0x51 && loc.start >= use.start && loc.end <= use.end) {
        const params = args.slice(0,-1).split(", ");
        const word = params[1], at = params.slice(1).join(", ").length + 1;
        const addr = memoryCharge.exec(price.fee)?.[1];
        const prev = rows[step-1];
        return /^x\d+$/.test(word) && imageLocal(visible, use.readingStart, word) &&
          loc.step === step && loc.role === "value" && loc.precision === "direct" &&
          loc.origins.length === 1 && loc.origins[0].pc === rows[step].pc && loc.origins[0].kind === "operation" &&
          loc.start === use.end - at && loc.end === loc.start + word.length &&
          loc.readingStart === use.readingEnd - at && loc.readingEnd === loc.readingStart + word.length &&
          /^\d+$/.test(addr) && prev && prev.pc + prev.width === rows[step].pc &&
          pushes(model.sites[model.pcIndex.get(prev.pc)], addr);
      }
      // A shared selection on one Boolean can place the JUMPI on
      // its actual argument. Match both ranges and the declared slot.
      if (loc && owner === def && def.flagCondition?.value && rows[step].opcode === 0x57 &&
          loc.start >= use.start && loc.end <= use.end) {
        const params = args.slice(0,-1).split(", ");
        const flag = def.flagCondition.index;
        const at = params.slice(flag).join(", ").length + 1;
        const text = params[flag];
        return flag > 0 && /^x\d+$/.test(text) && loc.step === step && loc.role === "statement" &&
          loc.precision === "direct" && loc.origins.length === 1 && loc.origins[0].pc === rows[step].pc &&
          loc.origins[0].kind === "operation" && loc.start === use.end - at && loc.end === loc.start + text.length &&
          loc.readingStart === use.readingEnd - at && loc.readingEnd === loc.readingStart + text.length &&
          rows[step].width === 1 && rows[step].gas === 10 && price.fee === "10";
      }
      if (!loc || loc.step !== step || loc.start < b.start || loc.end > b.end ||
          loc.readingStart < b.readingStart || loc.readingEnd > b.readingEnd ||
          !loc.origins.some(o => o.pc === rows[step].pc && o.kind === "operation")) return false;
      const offset = access.exec(decoder.decode(visible.subarray(loc.readingStart, loc.readingEnd)))?.[1];
      if (!offset) return true;
      const actual = offset.startsWith("x") ? args.slice(0, -1).split(", ")[Number(offset.slice(1))] : offset;
      if (rows[step].opcode === 0x5e) {
        const operation = decoder.decode(visible.subarray(loc.readingStart, loc.readingEnd));
        const operands = /^overlay\((x\d+), (\w+), slice_zero_padded\(\1, (\w+), (\w+)\)\)$/.exec(operation);
        const charge = copyCharge.exec(price.fee);
        const parameters = args.slice(0,-1).split(", ");
        return operands && charge?.[1] === "ranges" && operands.slice(2).every((arg,i) => {
          const variable = arg.startsWith("x") ? parameters[Number(arg.slice(1))] : arg;
          return variable && imageOffset(visible, use.readingStart, variable, charge[i+2], null, null, model.functions);
        });
      }
      return actual && imageOffset(visible, use.readingStart, actual, memoryCharge.exec(price.fee)?.[1], null, null, model.functions);
    }), conflict);
  }
}

function functionsIn(formal, full, visible, prefix, metered) {
  const {project} = metered;
  const conflict = "函数声明、调用位置与正文不一致。";
  const defs = formal.certificate.functions ?? [];
  requireField(Array.isArray(defs) && defs.length <= 1024, conflict);
  if (!defs.length) {
    requireField(!formal.reading.startsWith("fn "), conflict);
    return [];
  }
  const pair = p => p && nat(p.start) && nat(p.end) && p.start < p.end && p.end <= full.length &&
    nat(p.readingStart) && nat(p.readingEnd) && p.readingStart < p.readingEnd &&
    p.readingEnd <= visible.length && project(p.start) === p.readingStart && project(p.end) === p.readingEnd;
  let at = prefix.length, readingAt = 0;
  const index = [];
  for (const [i, def] of defs.entries()) {
    const p = def?.body;
    requireField(def?.id === i && pair(p) && p.start > at && p.readingStart > readingAt &&
      Array.isArray(def.calls) && def.calls.length >= 2, conflict);
    const header = decoder.decode(full.subarray(at, p.start));
    // The lowering may use a live word as the first priced argument.
    // Check the parameter numbers and arity in both invocation forms.
    const ordinary = /^fn f(\d+)\((x0: (bytes|uint256|bool)(?:, x\d+: (?:uint256|bool)){0,11})\) -> [a-z0-9*(), ]+ \{\n  $/.exec(header);
    const params = ordinary?.[2].split(", ") ?? [];
    const buffered = ordinary?.[3] === "bytes";
    const start = decoder.decode(visible.subarray(p.readingStart, p.readingStart + 4));
    const linear = start === "let ";
    const code = (start === "mut " || linear) && decoder.decode(visible.subarray(p.readingStart, p.readingEnd));
    const directCopy = start === "mut " && directCopies.find(p => code.startsWith(p));
    const standalone = start === "mut " && (wordCopies.includes(code) ||
      !!directCopy && code === directCopy + "(x4, x5, x6, x11)");
    const copySuffix = !!directCopy && !standalone ||
      linear && (code.startsWith("let (x12..x15) = {") || code.includes("\n    loop -> "));
    const copyImage = copySuffix && header.endsWith(") -> bytes {\n  ");
    const copy = standalone || copySuffix;
    const indexed = start === "mut " && !copy;
    const imageOnly = indexed && header.endsWith(") -> bytes {\n  ");
    if (indexed) requireField(buffered && params.length <= 7 &&
      (imageOnly || header.endsWith(") -> (uint256, bytes) {\n  ")) &&
      indexedImage(code, params.length, imageOnly, decoder.decode(full.subarray(p.start, p.end)), def, metered), conflict);
    if (copy) {
      const signature = "fn f" + i + "(x0: bytes, x1: uint256, x2: uint256, x3: uint256) -> ";
      if (directCopy) requireField(directCopyPrices(directCopy, decoder.decode(full.subarray(p.start, p.end)),
        def, metered), conflict);
      requireField(header.startsWith(signature) && (standalone
        ? header === signature + "(uint256, uint256, uint256, bytes) {\n  "
        : copyImage ? (directCopy ? code === directCopy + "x11" : copyPrefixes.some(prefix => code === prefix + "x15"))
        : (directCopy ? code.startsWith(directCopy + "let ") :
            copyPrefixes.some(prefix => code.startsWith(prefix) && code.length > prefix.length)) &&
          /^\((?:uint256, ){1,6}bytes\) \{\n  $/.test(header.slice(signature.length))), conflict);
    }
    const select = start.startsWith("if ");
    const checked = select && header.endsWith(") -> (uint256, bool) {\n  ") &&
      decoder.decode(visible.subarray(p.readingStart, p.readingEnd)).includes("(0, false)");
    const reply = header === "fn f" + i + "(x0: uint256, x1: bytes) -> bytes {\n  ";
    const replyBuffer = header === "fn f" + i +
      "(x0: uint256, x1: bytes, x2: bytes) -> (uint256, uint256, bytes) {\n  ";
    const word = !select && !linear && header === "fn f" + i + "(x0: uint256) -> bytes {\n  ";
    // The optimizer can pass the actual call flag into a shared branch
    // or computation. Only the leading parameter may be a byte image.
    const hasFlags = params.some(s => s.endsWith(": bool"));
    const scalars = params.length - Number(buffered);
    const cursor = header === "fn f" + i + "(x0: uint256) -> uint256 {\n  " && start[0] === "(" &&
      offsetChain(decoder.decode(visible.subarray(p.readingStart, p.readingEnd)),
        decoder.decode(full.subarray(p.start, p.end)), p.start, metered.charges);
    const typed = ordinary && ordinary[1] === String(i) &&
      params.every((s,n) => buffered && n === 0 ? s === "x0: bytes" :
        s === "x" + n + ": uint256" || s === "x" + n + ": bool") &&
      (hasFlags ? !copy && !indexed && scalars > 0 && scalars <= (select ? 6 : 11) &&
        (select || linear || buffered) :
        buffered || (select && params.length <= 6) || (linear && params.length <= 11));
    requireField(header === decoder.decode(visible.subarray(readingAt, p.readingStart)) &&
      (word || reply || replyBuffer || cursor || typed) &&
      !header.slice(0, -3).includes("\n") &&
      decoder.decode(full.subarray(p.end, p.end + 4)) === "\n}\n\n" &&
      decoder.decode(visible.subarray(p.readingEnd, p.readingEnd + 4)) === "\n}\n\n", conflict);
    const sentinel = replyBuffer ? replySentinel(decoder.decode(visible.subarray(p.readingStart, p.readingEnd)),
      decoder.decode(full.subarray(p.start, p.end)), p.start, metered) : null;
    requireField(!replyBuffer || (sentinel !== null && def.calls.length >= 3), conflict);
    if (reply) {
      const body = decoder.decode(visible.subarray(p.readingStart, p.readingEnd));
      const priced = decoder.decode(full.subarray(p.start, p.end));
      requireField(body === "slice(x1, 0, x0)" &&
        /^@gas\([23], [23], reply_range\(3, 0, 0, x0, 3\), 2, [23], memory\(0, 0, x0, 0\)\) slice\(x1, 0, x0\)$/.test(priced), conflict);
    }
    if (word) {
      const body = decoder.decode(visible.subarray(p.readingStart, p.readingEnd));
      requireField(/^\(hex"(?:[0-9a-f]{2})*" \+\+ pack_bytes<uint256>\(x0\)\)$/.test(body) &&
        body === decoder.decode(full.subarray(p.start, p.end)), conflict);
    }
    const wordLoad = header === "fn f" + i + "(x0: bytes, x1: uint256) -> uint256 {\n  " &&
      p.readingEnd - p.readingStart === wordLoadBody.length && p.end - p.start === wordLoadFile.length &&
      decoder.decode(visible.subarray(p.readingStart, p.readingEnd)) === wordLoadBody &&
      decoder.decode(full.subarray(p.start, p.end)) === wordLoadFile;
    const paddedRange = header === "fn f" + i +
      "(x0: bytes, x1: uint256, x2: uint256) -> (uint256, uint256, bytes) {\n  " &&
      (code === paddedRangeBody || code === scalarPaddedRangeBody);
    const wordPair = header === "fn f" + i + "(x0: bytes, x1: uint256, x2: uint256) -> (uint256, uint256) {\n  " &&
      p.readingEnd - p.readingStart === pairReading.length && p.end - p.start === pairFormal.length &&
      code === pairReading && decoder.decode(full.subarray(p.start, p.end)) === pairFormal;
    let flagCondition;
    if (select && hasFlags) {
      const first = decoder.decode(visible.subarray(p.readingStart, p.readingEnd)).split("\n", 1)[0];
      const guard = /^if (?:x(\d+)|!\(x(\d+)\)) \{$/.exec(first);
      const k = guard?.[1] ?? guard?.[2];
      if (k !== undefined && params[k] === "x" + k + ": bool")
        flagCondition = {index:Number(k), value:guard[1] !== undefined};
    }
    const choice = select && !buffered && !hasFlags && header.endsWith(") -> (uint256, uint256, bool) {\n  ") &&
      choiceGuard(decoder.decode(visible.subarray(p.readingStart, p.readingEnd)), params.length);
    const failure = header === "fn f" + i + "(x0: bytes, x1: bool) -> bytes {\n  " &&
      flagCondition?.index === 1 && flagCondition.value;
    let pivot;
    if (failure) {
      const text = decoder.decode(full.subarray(p.start, p.end));
      const marker = "\n  } else {\n";
      const split = text.indexOf(marker);
      if (text.startsWith("if x1 {\n") && split > 0 && split === text.lastIndexOf(marker))
        pivot = p.start + encoder.encode(text.slice(0, split)).length;
    }
    const messages = failure ? guardMessages(decoder.decode(visible.subarray(p.readingStart, p.readingEnd))) : undefined;
    const bound = boundRead(i, header, p, full, visible);
    index.push({...def, choice, failure, pivot, messages, start: at, readingStart: readingAt,
      header:header.trimEnd(), cursor, wordLoad, wordPair, paddedRange, flagCondition,
      boundRead:bound, indexResults:undefined,
      images:undefined, word, reply, replyBuffer, sentinel, wordCopy:copy, copySuffix, copyImage, directCopy, copyWindow:false, indexed, imageOnly, checked, buffered,
      indexedWhile:indexed && code.includes("\n  while "),
      wordAddress:buffered && params.length === 3 && header.endsWith(") -> uint256 {\n  ") &&
        start === "unpa" && p.readingEnd - p.readingStart < 128
        ? indexedWord(decoder.decode(visible.subarray(p.readingStart, p.readingEnd))) : undefined,
      inputs:replyBuffer ? 3 : reply ? 2 : params.length,
      unpriced:select && !buffered && !replyBuffer && !checked});
    at = p.end + 4;
    readingAt = p.readingEnd + 4;
  }
  const calls = [];
  const inner = innerCalls(index, full, visible, conflict);
  for (const def of index) {
    let previous = 0;
    for (const use of def.calls) {
      requireField(pair(use) && use.start >= previous, conflict);
      if (use.start < at) {
        const site = inner.get(use.start);
        requireField(site?.inner === def && use.readingStart === site.readingStart &&
          use.end === use.start + site.width && use.readingEnd === use.readingStart + site.width, conflict);
        inner.delete(use.start);
        (def.parents ??= new Map()).set(use, site.outer);
        previous = use.end;
        continue;
      }
      requireField(use.readingStart >= readingAt, conflict);
      const call = decoder.decode(visible.subarray(use.readingStart, use.readingEnd));
      const literal = def.word && /^f\d+\((0|[1-9]\d{0,4}|0x[1-9a-f][0-9a-f]{4,63})\)$/.exec(call);
      const head = "f" + def.id + "(";
      const image = def.buffered && /^f\d+\((x(?:0|[1-9]\d*))(?=, |\))/.exec(call)?.[1];
      const parts = def.wordCopy && call.slice(head.length, -1).split(", ");
      const condition = def.failure && call.startsWith(head + "buffer, (") && call.endsWith(")") &&
        call.slice(head.length + "buffer, ".length, -1);
      let pricedChoice = false;
      const valid = condition ? supportedGuard(condition) :
        def.wordCopy ? call.endsWith(")") && parts.length === 4 &&
        parts[0] === (image || "buffer") && parts.slice(1).every(copyOperand) :
        def.wordPair ? wordPairArguments(call) :
        def.wordLoad ? wordLoadArgument(call) :
        def.word ? literal && (literal[1].startsWith("0x") || Number(literal[1]) < 65536) :
        def.reply ? call === head + "evm.returndatasize(), evm.returndata())" :
        def.replyBuffer ? call === head + "evm.returndatasize(), buffer, evm.returndata())" :
        (def.buffered && !image ? /^f\d+\(buffer(?:, x(?:0|[1-9]\d*))*\)$/ :
          /^f\d+\(x(?:0|[1-9]\d*)(?:, x(?:0|[1-9]\d*))*\)$/).test(call) &&
          call.split(", ").length === def.inputs;
      requireField(valid && call.startsWith(head) &&
        decoder.decode(full.subarray(use.start, use.start + head.length)) === head, conflict);
      if (def.boundRead) checkBoundCall(def, use, head, call, full, visible, metered, conflict, index);
      if (def.checked) {
        // The real revert belongs to the caller. The tuple's second
        // result must control it, including for a nested decoder.
        const start = visible.lastIndexOf(10, use.readingStart - 1) + 1;
        const binding = decoder.decode(visible.subarray(start, use.readingStart));
        const result = /^( *)let \((x\d+), (x\d+)\) = $/.exec(binding);
        requireField(result && result[2] !== result[3], conflict);
        const head = ";\n" + result[1] + "if ";
        const arm = visible[use.readingEnd + head.length] === 33 ? oneArm : emptyThen(result[1]);
        const condition = arm.when ? "!(" + result[3] + ")" : result[3];
        const beforeExit = head + condition + arm.gap;
        const tail = beforeExit + 'revert hex""' + arm.close;
        requireField(decoder.decode(visible.subarray(use.readingEnd, use.readingEnd + tail.length)) === tail &&
          decoder.decode(full.subarray(use.end, use.end + tail.length)) === tail, conflict);
        (def.checkedExits ??= []).push(use.end + beforeExit.length);
      }
      if ((condition || !def.buffered || def.wordLoad || def.wordPair) && !def.reply) {
        const original = decoder.decode(full.subarray(use.start, use.end));
        // The projection already parses each price. Linear helpers, checked
        // decoders and reply captures may pay a prefix on their first argument.
        if (def.wordPair || def.cursor) requireField(original !== call, conflict);
        if (original !== call) {
          const args = call.slice(head.length);
          const price = original.slice(head.length, -args.length);
          if (def.wordPair) {
            const first = call.split(", ")[1];
            requireField(price.includes("memory(3, " + first + ", 32, 0)"), conflict);
          }
          pricedChoice = !!def.choice;
          requireField(!condition && !def.word && (!def.unpriced || pricedChoice) && original.endsWith(args) &&
            price.startsWith("@gas(") && price.endsWith(") ") && !price.includes("@", 1), conflict);
        }
      }
      calls.push({id:def.id, use, condition, pricedChoice, image});
      previous = use.end;
    }
  }
  requireField(!inner.size, conflict);
  // Several definitions can each consume the same prefix until no
  // stand-alone use remains. Each then owns a distinct call in its body
  // and must itself have a complete set of calls from the main program.
  for (const d of index) {
    if (!d.parents || d.calls.length > d.parents.size) continue;
    const owners = new Set(d.parents.values());
    requireField(owners.size === d.calls.length && owners.size >= 2 &&
      [...owners].every(owner => !owner.parents && owner.composed?.callee === d.id &&
        owner.calls.length >= 4 && owner.calls.every(use => use.start >= at)), conflict);
  }
  calls.sort((a,b) => a.use.start - b.use.start);
  imageCalls(calls, index, full, visible, metered, conflict);
  guardedCalls(calls, index, visible, conflict);
  let i = 0, pos = readingAt, unit = 0;
  const main = decoder.decode(visible.subarray(readingAt));
  requireField((main.match(/^ *buffer = overlay\(x/gm)?.length ?? 0) === (metered.updates?.size ?? 0), conflict);
  // Each full invocation has already been checked against its declaration.
  // Visit every unquoted function token and require exactly one anchor.
  const arg = String.raw`(?:x\d+|0x[0-9a-f]+|\d+|\((?:0x[0-9a-f]+|\d+) \+ x\d+\)|\(x\d+ \+ (?:0x[0-9a-f]+|\d+)\))`;
  const inputs = String.raw`(?:buffer, ${guardExpression}|(?:buffer|${arg})(?:, ${arg})*|evm\.returndatasize\(\), (?:buffer, )?evm\.returndata\(\))`;
  const token = new RegExp(String.raw`"[^"\n]*"|\bf(\d+)\((?:${inputs}\))?`, "g");
  for (const hit of main.matchAll(token)) {
    if (!hit[1]) continue;
    pos += encoder.encode(main.slice(unit, hit.index)).length;
    const call = calls[i++];
    requireField(call?.id === Number(hit[1]) && call.use.readingStart === pos &&
      call.use.readingEnd === pos + hit[0].length && call.use.start >= at, conflict);
    pos += hit[0].length;
    unit = hit.index + hit[0].length;
    at = call.use.end;
  }
  requireField(i === calls.length, conflict);
  return index;
}

// Physical order for a guarded call is prefix, first failure, selected
// body, second failure. The two failures share a call in the text but
// occupy different arms. Keep a separate cursor for each arm. These
// boundaries are used only for ordering. Locations stay on actual tokens.
function paymentWindows(defs) {
  if (!defs.some(d => d.ordered || d.parents)) return defs;
  const windows = [];
  for (const d of defs) {
    if (d.parents) {
      // One written call in a declaration executes once per caller.
      // The last parenthesis orders the callee's charges immediately
      // ahead of the caller's body. It is never a source location.
      const calls = d.calls.flatMap(u => {
        const owner = d.parents.get(u);
        return owner ? owner.calls.map(site => ({end:site.end - 1})) : [u];
      }).sort((a,b) => a.end - b.end);
      windows.push({body:d.body, calls});
      continue;
    }
    if (!d.ordered) {
      windows.push(d);
      continue;
    }
    const sites = d.calls.map(use => d.ordered.get(use));
    if (d.choice) {
      windows.push({body:d.body, calls:sites.map(s => ({end:s.exit.start}))});
    } else {
      windows.push({body:{start:d.pivot, end:d.body.end}, calls:sites.map(s => s.gate)});
      windows.push({body:{start:d.body.start, end:d.pivot}, calls:d.calls});
    }
  }
  return windows;
}

// Validate a subsequence of the expanded payment order without
// constructing all expansions. A repeated price in a declaration must
// advance to a distinct, later call when its position wraps.
function priceOrder(defs) {
  let boundary = 0, active, inside = 0;
  const next = new Map();
  const end = defs.at(-1)?.body.end ?? 0;
  const windows = paymentWindows(defs);
  return loc => {
    if (loc.start >= end) {
      if (loc.start < boundary) return false;
      boundary = loc.end;
      active = undefined;
      return true;
    }
    const def = windows.find(d => d.body.start <= loc.start && loc.end <= d.body.end);
    if (!def) return false;
    if (active !== def || loc.start < inside) {
      let i = next.get(def) ?? 0;
      while (i < def.calls.length && def.calls[i].end <= boundary) i++;
      if (i === def.calls.length) return false;
      boundary = def.calls[i].end;
      next.set(def, i + 1);
      active = def;
    }
    inside = loc.end;
    return true;
  };
}

// Each linear row records its whole price. A paid range also records
// the new extent, which changes what the next expansion will cost.
function closedPrice(row, token, words) {
  if (token === String(row.gas)) return words;
  if (row.width !== 1 || token.length > 265) return null;
  const copy = row.opcode === 0x5e;
  if (!token.startsWith(copy ? "ranges(" : "memory(") || !token.endsWith(")")) return null;
  const args = token.slice(7, -1).split(", ");
  if (args.length !== (copy ? 5 : 4) ||
      args.some(x => !/^(?:0|[1-9]\d{0,77})$/.test(x) || BigInt(x) >= 2n ** 256n)) return null;
  const price = args.map(BigInt);
  const base = price.shift(), rate = price.pop(), length = price.pop();
  switch (row.opcode) {
    case 0x51: case 0x52: case 0x53:
      if (base !== 3n || rate !== 0n || length !== (row.opcode === 0x53 ? 1n : 32n)) return null;
      break;
    case 0x20: if (base !== 30n || rate !== 6n) return null; break;
    case 0x5e: if (base !== 3n || rate !== 3n) return null; break;
    case 0xf3: case 0xfd: if (base !== 0n || rate !== 0n) return null; break;
    default: return null;
  }
  if (length === 0n) return null;
  const cost = n => 3n * n + n * n / 512n;
  const end = (price.reduce((a, b) => a > b ? a : b) + length + 31n) / 32n;
  const total = base + cost(end) - cost(words) + rate * ((length + 31n) / 32n);
  return end > words && total === BigInt(row.gas) ? end : null;
}

// Use the same bounded predecessor and stack rules for every
// metadata check. Only a closed expression can prove a return address.
function sourceSlots(model, check) {
  const {a, sites, pcIndex, hir} = model;
  const rows = a.formal.certificate.rows;
  const site = row => sites[pcIndex.get(row.pc)];

  function pushedEdge(i, dest) {
    return i > 0 && rows[i - 1].pc + rows[i - 1].width === rows[i].pc &&
      dest.opcode === 0x5b && pushes(site(rows[i - 1]), dest.pc);
  }

  // The trace lists siblings in source order. On entry to the
  // second arm the intervening code belongs to the other successor,
  // which can end at a join, a loop transfer or an early exit.
  // A sibling can contain thousands of rows. Index its other entry
  // once. Each deferred edge is tied to a physical JUMPI, its PUSH
  // and its first observed successor, and is consumed on first use.
  let siblings;
  function otherSuccessor(step) {
    if (siblings) return siblings.get(step) ?? null;
    siblings = new Map();
    const pending = new Map(), twins = new Map();
    for (let i = 1; i < rows.length; i++) {
      const row = rows[i];
      // Internal calls may reach the same destination before the
      // deferred arm. Do not spend a sibling edge on such a return.
      const prior = rows[i - 1];
      if (pending.has(row.pc) && (prior.opcode === 0x56 || prior.pc + prior.width !== row.pc ||
          [0, 0xf3, 0xfd, 0xfe, 0xff].includes(prior.opcode)) &&
          !(prior.opcode === 0x57 && pushedEdge(i - 1, row)) &&
          !(prior.opcode === 0x56 && row.opcode === 0x5b &&
            (i < 2 || rows[i - 2].opcode < 0x60 || rows[i - 2].opcode > 0x7f || pushedEdge(i - 1, row)))) {
        siblings.set(i, pending.get(row.pc));
        pending.delete(row.pc);
      }
      if (row.opcode !== 0x57 || i + 1 === rows.length) continue;
      const enter = rows[i + 1], fall = row.pc + 1;
      // A branch on an earlier comparison can duplicate the paid
      // ISZERO / PUSH / JUMPI suffix in the two arms. Each copy owns
      // its original charges. Rejoin at the common comparison only
      // for opposite edges with exactly the same physical test.
      const old = twins.get(row.pc);
      twins.set(row.pc, i);
      if (old && old + 1 < i && rows[old + 1].pc !== enter.pc &&
          (rows[old + 1].pc === fall ? pushedEdge(i, enter) : enter.pc === fall && pushedEdge(old, rows[old + 1]))) {
        let a = old - 1, b = i - 1;
        if (pushedEdge(i, enter.pc === fall ? rows[old + 1] : enter) && rows[a].pc === rows[b].pc) {
          while (a > 0 && b > old + 1 && rows[a - 1].pc === rows[b - 1].pc &&
              rows[a - 1].opcode === 0x15 && rows[a - 1].pc + 1 === rows[a].pc) {
            a--;
            b--;
          }
          if (a > 0 && b > old + 1 && [0xfd, 0xfe].includes(rows[b - 1].opcode) &&
              rows[a - 1].pc + rows[a - 1].width === rows[a].pc &&
              rows[a - 1].opcode >= 0x10 && rows[a - 1].opcode <= 0x15)
            siblings.set(b, a - 1);
        }
      }
      if (enter.pc !== fall) {
        if (pushedEdge(i, enter)) pending.set(fall, i);
      } else {
        const source = rows[i - 1];
        if (source.opcode < 0x60 || source.opcode > 0x7f || source.pc + source.width !== row.pc) continue;
        const pc = Number(BigInt("0x" + site(source).bytes.slice(4)));
        if (pc !== fall && Number.isSafeInteger(pc) && sites[pcIndex.get(pc)]?.bytes === "0x5b")
          pending.set(pc, i);
      }
    }
    return siblings.get(step) ?? null;
  }

  function predecessor(step, budget) {
    const prev = rows[step - 1], next = rows[step];
    if (prev.opcode === 0x56 || prev.opcode === 0x57) {
      if (pushedEdge(step - 1, next)) return step - 1;
      if (prev.opcode === 0x57 && prev.pc + 1 === next.pc) return step - 1;
    } else if (![0, 0xf3, 0xfd, 0xfe, 0xff].includes(prev.opcode) && prev.pc + prev.width === next.pc) {
      return step - 1;
    }
    const sibling = otherSuccessor(step);
    if (sibling !== null) return sibling;
    if (prev.opcode === 0x56 && next.opcode === 0x5b && returned(step - 1, next, budget))
      return step - 1;
    return null;
  }

  const producer = stackProducer(rows, hir, check, predecessor);

  // Fold bounded, closed stack expressions only. An unknown value
  // cannot become a target merely by matching a JUMPDEST somewhere.
  function word(i, budget, depth = 0) {
    if (i === undefined || depth >= 12 || budget.left <= 0) return;
    const row = rows[i], op = row.opcode;
    if (op === 0x5f) return 0n;
    if (op >= 0x60 && op <= 0x7f) return BigInt("0x" + site(row).bytes.slice(4));
    if (![1, 2, 3, 4, 10, 21, 22, 23, 24, 25, 27, 28].includes(op)) return;
    const arg = slot => word(producer(i, slot, budget), budget, depth + 1);
    const a = arg(0);
    if (a === undefined) return;
    const wrap = x => BigInt.asUintN(256, x);
    if (op === 0x15) return a ? 0n : 1n;
    if (op === 0x19) return wrap(~a);
    const b = arg(1);
    if (b === undefined) return;
    switch (op) {
      case 1: return wrap(a + b);
      case 2: return wrap(a * b);
      case 3: return wrap(a - b);
      case 4: return b ? a / b : 0n;
      case 10: if (b <= 255n) return wrap(a ** b); return;
      case 22: return a & b;
      case 23: return a | b;
      case 24: return a ^ b;
      case 27: return a < 256n ? wrap(b << a) : 0n;
      case 28: return a < 256n ? b >> a : 0n;
    }
  }

  const returns = new Set();
  function returned(i, dest, budget = {left:65536, depth:0}) {
    if (returns.has(i)) return true;
    if ((budget.depth ?? 0) >= 48) return false;
    budget.depth = (budget.depth ?? 0) + 1;
    const target = word(producer(i, 0, budget), budget);
    budget.depth--;
    if (target !== BigInt(dest.pc)) return false;
    returns.add(i);
    return true;
  }

  return {pushedEdge, otherSuccessor, predecessor, producer, word, returned};
}

// Both jumps keep a direct statement on their own operand. The two
// failure paths can then share one printed exit and its entire price.
// Validate that exact window before giving the earlier path a cursor.
function joinedGuards(model, body, full, visible, metered, mainStart) {
  const {a, occurrences, sites, pcIndex, hir} = model;
  const rows = a.formal.certificate.rows;
  const {charges, cuts, project} = metered;
  const check = ok => requireField(ok, "短路检查的判断、退出位置或资源检查点与证书行不一致。");
  const raw = (lo, hi) => decoder.decode(full.subarray(lo, hi));
  const read = (lo, hi) => decoder.decode(visible.subarray(lo, hi));
  const text = loc => read(loc.readingStart, loc.readingEnd);
  const site = row => sites[pcIndex.get(row.pc)];
  const exits = new Map(), expected = new Map(), early = new Map();
  const guards = {full:new Map(), reading:new Map(), links:new Map()};
  const checked = new Set(), reserved = new Set(), reused = new Set();

  // A long list can have adjacent @gas groups. Walk the tokens already
  // recognized by the projection, including any nested price arguments.
  function before(end) {
    let lo = 0, hi = cuts.length;
    while (lo < hi) {
      const mid = (lo + hi) >>> 1;
      if (cuts[mid].end <= end) lo = mid + 1; else hi = mid;
    }
    let i = lo, start = end;
    while (i && cuts[i - 1].end === start && cuts[i - 1].fee !== null) start = cuts[--i].start;
    const fees = [];
    for (; i < lo; i++) {
      const cut = cuts[i];
      let at = cut.start + 5;
      while (at < cut.end - 2) {
        const token = charges.get(at);
        check(token && token.end > at && token.end <= cut.end - 2);
        fees.push({start:at, ...token});
        at = token.end + 2;
      }
      check(at === cut.end);
    }
    return {start, fees};
  }

  // Cross-check in both directions. Even an unmetered INVALID needs
  // both exit occurrences if the right predicate owns its own jump.
  for (const loc of body) {
    if (loc.start < mainStart || loc.role !== "statement") continue;
    const op = rows[loc.step].opcode;
    if (op === 0xfe || op === 0xfd && raw(loc.start, loc.end) === 'revert hex""')
      indexValue(exits, loc.start, loc);
    if (op !== 0x57 || full[loc.end] !== 41) continue;
    const suffix = raw(loc.end, loc.end + 5);
    const negate = suffix === ")) { ", explicit = suffix.startsWith(") {\n");
    if (!negate && !explicit && !suffix.startsWith(") { ")) continue;
    const start = before(loc.start).start;
    if (start === loc.start || ![" && ", " || "].includes(raw(start - 4, start))) continue;
    const arm = explicit ? emptyThen(indentAt(visible,loc.readingStart)) : oneArm;
    const gap = (negate ? "))" : ")") + arm.gap;
    const first = loc.end + gap.length;
    if (raw(loc.end,first) !== gap) continue;
    const end = full.indexOf(10,first) - (explicit ? 0 : arm.close.length);
    if (end <= first || raw(end,end+arm.close.length) !== arm.close) continue;
    for (const terminal of ['revert hex""', "invalid"]) {
      const at = end - terminal.length;
      if (at >= first && raw(at,end) === terminal && before(at).start === first) {
        check(!expected.has(at));
        expected.set(at, {...arm, right:loc, negate, gap});
      }
    }
  }
  for (const at of expected.keys()) check(exits.get(at)?.length === 2);

  const {pushedEdge, otherSuccessor, predecessor, producer, word, returned} = sourceSlots(model, check);

  // Exchanging both source PCs and origins can preserve every cost.
  // Check each interior edge as well as the two conditional transfers.
  function path(first, last) {
    check(nat(first) && last < rows.length);
    for (let i = first; i < last; i++) {
      const row = rows[i], next = rows[i + 1];
      if (row.opcode !== 0x56 && row.pc + row.width === next.pc) continue;
      check(next.opcode === 0x5b && ((row.opcode === 0x56 || row.opcode === 0x57) &&
        i > first && pushedEdge(i, next) || row.opcode === 0x56 && returned(i, next)));
    }
  }

  function direct(step, role, extra = 0) {
    const loc = occurrences.get(step + "." + role);
    check(loc && loc.role === role && loc.step === step && loc.precision === "direct" &&
      loc.origins.length === extra + 1 && !checked.has(loc));
    for (const [i, o] of loc.origins.entries()) {
      // Comparison origins follow the JUMPI in their source order,
      // ending just before the PUSH of the destination.
      const row = rows[i ? step - extra - 2 + i : step];
      check(row && row.gas === hir[row.pc].baseGas && o.pc === row.pc && o.hirIndex === row.pc &&
        o.start === row.pc && o.end === row.pc + 1 &&
        o.kind === (role === "resource" ? "gas-checkpoint" : "operation"));
    }
    checked.add(loc);
    return loc;
  }

  let firstJump, secondJump, firstExit;
  function feePredecessor(step) {
    // Reaching the right predicate means the first exit was skipped.
    const i = step === firstExit + 1 ? firstJump : step - 1;
    const row = rows[i], op = row.opcode;
    if (i !== firstJump && i !== secondJump &&
        (op === 0x56 || op === 0x57 || row.pc + row.width !== rows[step].pc)) return null;
    return i;
  }

  function binding(i) {
    const row = rows[i], loc = occurrences.get(i + ".value");
    if (row && hir[row.pc].produced === 1 && loc?.step === i && loc.role === "value" &&
        loc.precision === "direct" && loc.origins[0]?.pc === row.pc && loc.origins[0].kind === "operation") {
      const start = visible.lastIndexOf(10, loc.readingStart - 1) + 1;
      return /^ *let (x\d+) = $/.exec(read(start, loc.readingStart))?.[1];
    }
  }

  // Price annotations stop at another branch or an opaque producer.
  // Unobserved dynamic arguments still require independent replay.
  function checkWord(step, slot, arg) {
    const i = producer(step, slot, {left:64}, feePredecessor);
    if (i === undefined) return;
    const row = rows[i], op = row.opcode;
    if (op >= 0x5f && op <= 0x7f && (!occurrences.get(i + ".value") || !arg.startsWith("x"))) {
      check(!arg.startsWith("x") && arg.length <= 78 &&
        (op === 0x5f ? arg === "0" : pushes(site(row), arg)));
    } else {
      const name = binding(i);
      if (name && arg !== name) {
        // Constant propagation can specialize the fee while the
        // original charged binding remains available in the text.
        const loc = occurrences.get(i + ".value");
        check(/^\d/.test(arg) && copyOperand(arg) && loc.origins.length === 1 &&
          text(loc) === arg && raw(loc.start, loc.end) === arg &&
          full[loc.end] === 59 && visible[loc.readingEnd] === 59);
      }
    }
  }

  function paid(step, fees, target) {
    return fees.map((token, i) => {
      const loc = direct(step + i, "resource");
      check(loc.start === token.start && loc.end === token.end &&
        loc.readingStart === target.readingStart && loc.readingEnd === target.readingEnd);
      const op = rows[loc.step].opcode;
      if (op === 0x5e || op === 0x3e) {
        const args = copyCharge.exec(token.fee);
        check(args);
        args.slice(2).forEach((arg, n) => checkWord(loc.step, n, arg));
      } else if (op === 0x37 || op === 0x39 || op === 0x51 || op === 0x52 || op === 0x53) {
        const args = memoryCharge.exec(token.fee);
        check(args);
        checkWord(loc.step, 0, args[1]);
        if (op === 0x37 || op === 0x39) checkWord(loc.step, 2, args[2]);
      } else if (op === 0x20 || op === 0x0a) {
        const args = (op === 0x20 ? hashCharge : exponentCharge).exec(token.fee);
        check(args);
        if (op === 0x20) checkWord(loc.step, 0, args[1]);
        checkWord(loc.step, 1, args.at(-1));
      }
      return loc;
    });
  }

  // Keep the AND's own occurrence even when the comparison uses
  // only the resulting address. A single mask can serve both sides.
  function addressInput(i, budget) {
    if (rows[i]?.opcode !== 0x16) return;
    const mask = (1n << 160n) - 1n;
    for (const slot of [0, 1]) {
      if (word(producer(i, slot, budget), budget) === mask)
        return producer(i, 1 - slot, budget);
    }
  }

  // The immediately preceding decoder can establish that an input
  // word already fits the mask. Match the same stack producer on
  // both sides, the actual pass edge and the intervening failure.
  function addressGuard(i, name, first, budget) {
    if (rows[first - 1]?.opcode !== 0xfd) return false;
    for (let j = first - 2; j > 0 && j >= first - 24; j--) {
      if (rows[j].opcode !== 0x57) continue;
      const test = occurrences.get(j + ".statement");
      if (!test || test.precision !== "direct" || !pushedEdge(j, rows[first]) ||
          rows[j].pc + 1 !== rows[j + 1].pc || !castTest(visible, test, name, "cast<address>(" + name + ")"))
        return false;
      const cmp = producer(j, 1, budget);
      if (rows[cmp]?.opcode !== 0x14) return false;
      const a = producer(cmp, 0, budget), b = producer(cmp, 1, budget);
      if (!((a === i && addressInput(b, budget) === i) ||
            (b === i && addressInput(a, budget) === i))) return false;
      path(j + 1, first - 1);
      return true;
    }
    return false;
  }

  // A shared word reader has one declaration but many callers.
  // Use the actual paid buffer argument to identify the right result.
  function returnedWord(i, name, test, first) {
    const loc = occurrences.get(i + ".value");
    if (i !== first - 1 || rows[i]?.opcode !== 0x51 || !loc || loc.precision !== "direct" ||
        loc.origins.length !== 1 || loc.origins[0].kind !== "operation" || loc.origins[0].pc !== rows[i].pc) return false;
    const bind = imageLocal(visible, test.readingStart, name);
    if (!bind?.slot || !bind.plain) return false;
    const label = /^f(\d+)\(buffer(?:, (x\d+|\d+|0x[\da-f]+))?\);$/.exec(bind.rhs);
    if (!label) return false;
    const def = model.functions[Number(label[1])];
    const use = def?.calls.find(c => c.readingEnd === bind.end - 1);
    if (!use || use.readingEnd - use.readingStart !== bind.rhs.length - 1 ||
        loc.readingStart !== def.body.readingStart || loc.readingEnd !== def.body.readingEnd) return false;
    const body = text(loc);
    const readAt = /^unpack_bytes<uint256>\(slice_zero_padded\(x0, (x1|\d+|0x[\da-f]+), 32\)\)$/.exec(body);
    if (!readAt || (readAt[1] === "x1") !== !!label[2]) return false;
    const offset = label[2] || readAt[1];
    const arg = use.start + label[1].length + 2;
    const cursor = use.end - (label[2] ? label[2].length + 3 : 1);
    const price = before(cursor - 6);
    return price.start === arg && raw(cursor - 6, cursor) === "buffer" &&
      price.fees.at(-1)?.fee === "memory(3, " + offset + ", 32, 0)";
  }

  // A second environment read may use the immutable name of its
  // first result. It must still own this exact occurrence.
  function repeatedField(i, name, start) {
    const loc = occurrences.get(i + ".value");
    if (!loc || loc.precision !== "direct" || loc.start !== start || loc.end !== start + name.length ||
        text(loc) !== name || loc.readingStart !== project(start) || loc.origins.length !== 1 ||
        loc.origins[0].pc !== rows[i].pc || loc.origins[0].kind !== "operation") return false;
    const input = imageLocal(visible, loc.readingStart, name);
    const getters = {0x30:"address", 0x32:"origin", 0x33:"caller", 0x34:"callvalue", 0x36:"calldatasize"};
    return input?.slot && input.plain && getters[rows[i].opcode] &&
      input.rhs === "evm." + getters[rows[i].opcode] + "();";
  }

  // A later MLOAD can reuse the first read or an untouched zero
  // word. Require the exact subexpression under the mask. Stop at
  // an unknown writer or when we cannot follow the original path.
  function readAgain(i, name, start, budget) {
    const loc = occurrences.get(i + ".value");
    const charge = occurrences.get(i + ".resource");
    if (rows[i]?.opcode !== 0x51 || charge?.step !== i ||
        charge.precision !== "direct" || !memoryCharge.test(raw(charge.start, charge.end))) return false;
    if (loc && (loc.step !== i || loc.role !== "value" ||
        loc.precision !== "direct" || loc.origins.length !== 1 ||
        loc.origins[0].pc !== rows[i].pc || loc.origins[0].kind !== "operation" ||
        loc.start !== start || loc.end !== start + name.length ||
        loc.readingStart !== project(start) || text(loc) !== name)) return false;
    const number = (k, slot) => word(producer(k, slot, budget), budget);
    const at = number(i, 0), zero = name === "0";
    let local;
    if (!zero) {
      local = imageLocal(visible, project(start), name);
      if (!local?.slot || !local.plain || at === undefined) return false;
    }
    let j = i;
    while (j > 0 && budget.left-- > 0) {
      j = predecessor(j, budget);
      if (j === null) return false;
      const op = rows[j].opcode;
      if (!zero && op === 0x51 && binding(j) === name) {
        const read = occurrences.get(j + ".value");
        const address = at < 65536n ? String(at) : "0x" + at.toString(16);
        return local.end === read.readingEnd + 1 && at === number(j, 0) &&
          local.rhs === "unpack_bytes<uint256>(slice_zero_padded(buffer, " + address + ", 32));";
      }
      if ([0xf1, 0xf2, 0xf4, 0xfa].includes(op)) return false;
      if ([0x37, 0x39, 0x3c, 0x3e, 0x52, 0x53, 0x5e].includes(op)) {
        const size = op === 0x52 ? 32n : op === 0x53 ? 1n : number(j, op === 0x3c ? 3 : 2);
        if (size === 0n) continue;
        const off = number(j, op === 0x3c ? 1 : 0);
        if (at === undefined || off === undefined || size === undefined || off < at + 32n && at < off + size)
          return false;
      }
    }
    return zero && j === 0 && rows[0].pc === 0;
  }

  // ReadTest forwards the operand through stack rearrangements and
  // through internal returns. Follow the actual comparison feeding
  // this JUMPI, including negations added after an internal call.
  function forwardedOperand(field, first, test, arg, start, pass) {
    const budget = {left:2048};
    const from = (i, slot) => producer(i, slot, budget);
    let eq = from(test.step, 1);
    let equal = pass;
    while (eq > field.step && rows[eq].opcode === 0x15) {
      equal = !equal;
      eq = from(eq, 0);
    }
    // EQ is nonzero on equality. SUB and XOR are nonzero on
    // inequality, including on words that wrap modulo 2^256.
    check(eq > field.step && (equal ? rows[eq].opcode === 0x14 :
      rows[eq].opcode === 3 || rows[eq].opcode === 0x18));
    const a = from(eq, 0), b = from(eq, 1);
    function sameField(i) {
      if (i === field.step) return true;
      // Two physical reads of one immutable field can map to its
      // sole printed occurrence. Both retain their own operation.
      const loc = occurrences.get(i + ".value"), op = rows[i]?.opcode;
      if (!(i > field.step && i < eq && [0x30, 0x32, 0x33, 0x34, 0x36].includes(op) &&
        rows[field.step].opcode === op && loc?.step === i && loc.precision === "direct" &&
        loc.origins.length === 1 && loc.origins[0].pc === rows[i].pc && loc.origins[0].kind === "operation" &&
        loc.start === field.start && loc.end === field.end &&
        loc.readingStart === field.readingStart && loc.readingEnd === field.readingEnd)) return false;
      reused.add(direct(i, "value"));
      return true;
    }
    const isField = i => sameField(i) || sameField(addressInput(i, budget));
    const left = isField(a);
    check(left !== isField(b));
    let i = left ? b : a;
    check(i !== undefined);
    if (/^x(?:0|[1-9]\d*)$/.test(arg)) {
      if (binding(i) !== arg && !returnedWord(i, arg, test, first) && !repeatedField(i, arg, start) &&
          !readAgain(i, arg, start, budget)) {
        // A known address can pass through a redundant 160-bit mask.
        const inner = addressInput(i, budget);
        const value = occurrences.get(inner + ".value");
        check(value && binding(inner) === arg && ([0x30, 0x32, 0x33, 0x41].includes(rows[inner].opcode) ||
          text(value).startsWith("cast<address>(") || addressGuard(inner, arg, first, budget)));
      }
      return;
    }
    while (i >= first && !occurrences.get(i + ".value")) {
      const inner = addressInput(i, budget);
      check(inner !== undefined && inner < i);
      i = inner;
    }
    const value = occurrences.get(i + ".value");
    check(value?.step === i && value.role === "value" && value.precision === "direct" &&
      value.start === start && value.end === test.end - 1 &&
      value.readingStart === project(start) && value.readingEnd === test.readingEnd - 1 &&
      value.origins.length === 1 && value.origins[0].pc === rows[i].pc && value.origins[0].kind === "operation");
    const cast = /^cast<address>\((?:(0|x(?:0|[1-9]\d*))|\((x(?:0|[1-9]\d*)) >> ([1-9]\d{0,2})\))\)$/.exec(arg);
    if (cast) {
      let source = addressInput(i, budget);
      if (cast[2]) {
        // A byte-packed field can shift down before the 160-bit
        // mask. The exact subexpression has its own physical row.
        const shift = occurrences.get(source + ".value");
        const n = BigInt(cast[3]), op = rows[source]?.opcode;
        const begin = start + "cast<address>(".length;
        check(n < 256n && (op === 4 || op === 0x1c) && shift?.step === source &&
          shift.role === "value" && shift.precision === "direct" &&
          shift.start === begin && shift.end === value.end - 1 &&
          shift.readingStart === project(begin) && shift.readingEnd === value.readingEnd - 1 &&
          shift.origins.length === 1 && shift.origins[0].pc === rows[source].pc &&
          shift.origins[0].kind === "operation");
        const amount = word(from(source, op === 4 ? 1 : 0), budget);
        check(amount === (op === 4 ? 1n << n : n) && binding(from(source, op === 4 ? 0 : 1)) === cast[2]);
        return;
      }
      if (rows[source]?.opcode === 4 && word(from(source, 1), budget) === 1n)
        source = from(source, 0);
      check(binding(source) === cast[1] || returnedWord(source, cast[1], test, first) ||
        readAgain(source, cast[1], start + "cast<address>(".length, budget));
      return;
    }
    function input(slot) {
      const k = from(i, slot);
      const name = binding(k);
      if (name) return name;
      const row = rows[k];
      check(row && row.opcode >= 0x5f && row.opcode <= 0x7f);
      if (row.opcode === 0x5f) return "0";
      const word = BigInt("0x" + site(row).bytes.slice(4));
      return word < 65536n ? String(word) : "0x" + word.toString(16);
    }
    const op = rows[i].opcode, x = input(0), y = input(1);
    const sign = {1:"+",2:"*",3:"-",4:"/",6:"%",16:"<",17:">",20:"==",22:"&",23:"|",24:"^",27:"<<",28:">>"}[op];
    check(sign);
    const [l, r] = op >= 27 ? [y, x] : [x, y];
    const binary = "(" + l + " " + sign + " " + r + ")";
    check(arg === (op === 16 || op === 17 || op === 20 ? "bool.word(" + binary + ")" : binary));
  }

  // The next transfer can assign a dispatcher label. Serialized
  // arms between it and its destination are separate functions of
  // that label, with no physical edge to follow between them.
  // regionsIn validates every label, transfer and projected span.
  let transfers;
  function dispatchAfter(exit) {
    const regions = a.formal.certificate.regions;
    if (!regions) return;
    if (!transfers) {
      check(Array.isArray(regions) && regions.length <= rows.length);
      transfers = new Map();
      for (const region of regions) {
        check(Array.isArray(region?.jumps));
        for (const jump of region.jumps) {
          check(nat(jump?.start));
          transfers.set(jump.start, region);
        }
      }
    }
    let start = exit.end + expected.get(exit.start).close.length;
    if (full[start++] !== 10) return;
    while (full[start] === 32) start++;
    const region = transfers.get(start);
    if (!region) return;
    check(rows[region.step]?.opcode === 0x5b && rows[region.step].pc === region.pc);
    return region.pc;
  }

  // Keep the two projected operands opaque. Check the surrounding
  // syntax and the jump's own terminal price, not an arithmetic model.
  function predicate(loc, fees, target, pass, exit) {
    const step = loc.step, count = loc.origins.length - 1, jump = rows[step];
    check(jump.opcode === 0x57 && jump.gas === 10 && site(jump).name === "JUMPI" &&
      count >= 0 && fees.length >= count + 2 && fees.at(-1).fee === "10");
    direct(step, "statement", count);
    const first = step + 1 - fees.length, dest = rows[step - 1], fail = rows[step + 1];
    let next = rows[exit.step + 1]?.pc ?? hir.length;
    path(first, step);
    // The second exit can be the end of a larger conditional arm.
    // In that case the next serialized row belongs to a sibling.
    // Follow its actual incoming edges backwards from the common join.
    if (step === secondJump && !(pass ? pushes(site(dest), next) : next === jump.pc + 1)) {
      const transfer = dispatchAfter(exit);
      if (transfer !== undefined) next = transfer;
      else {
        const start = exit.step + 1;
        const fork = otherSuccessor(start);
        check(fork !== null && fork < firstJump);
        const budget = {left:4096};
        let end = start + 1;
        while (end < rows.length && end - start <= 4096 &&
            !(pass ? pushes(site(dest), rows[end].pc) : rows[end].pc === jump.pc + 1)) end++;
        check(end < rows.length && end - start <= 4096 && rows[end].opcode === 0x5b);
        const target = rows[end];
        next = target.pc;
        let parent = fork;
        while (end > start && budget.left-- > 0) {
          const i = predecessor(end, budget);
          check(i !== null && i < end);
          if (i < start) {
            // An outer alternative may appear after this sibling and
            // before the common continuation. Its preceding jump must
            // reach that same continuation independently.
            check(i === otherSuccessor(end) && i < parent && rows[end - 1].opcode === 0x56 &&
              pushedEdge(end - 1, target));
            parent = i;
            end--;
          } else end = i;
        }
        check(end === start);
      }
    }
    check(pushes(site(dest), pass ? next : fail.pc) &&
      (pass ? fail.pc : next) === jump.pc + 1 && sites[pcIndex.get(pass ? next : fail.pc)]?.bytes === "0x5b");
    // Do not lose an immediate comparison origin. A separately mapped
    // Boolean value feeding the jump already owns its operation.
    const prior = step - count - 2;
    if (prior >= first && rows[prior].opcode >= 0x10 && rows[prior].opcode <= 0x15) {
      const value = occurrences.get(prior + ".value");
      if (value) check(value.step === prior && value.role === "value");
      else {
        // Constant propagation can discharge a chain of ISZEROs
        // on a literal before it becomes the first operand of EQ.
        const budget = {left:64};
        const literal = word(prior, budget);
        const other = occurrences.get(producer(prior + 1, 1, budget) + ".value");
        const same = other?.start === loc.start && other.end === loc.end &&
          other.readingStart === loc.readingStart && other.readingEnd === loc.readingEnd;
        check(count > 0 && rows[prior].opcode === 0x15 && rows[prior + 1].opcode === 0x14 &&
          producer(prior + 1, 0, budget) === prior && literal !== undefined &&
          [" == ", " != "].some(sign => text(loc).startsWith("(" + literal + sign) ||
            same && text(loc).endsWith(sign + literal + ")")));
      }
    }
    const operand = text(loc).replace(/"[^"\n]*"/g, '""');
    let depth = 0;
    check(operand && !/[{};\n]/.test(operand));
    for (const ch of operand) {
      if (ch === "(") depth++;
      if (ch === ")") check(--depth >= 0);
      if (!depth) check(!/\s/.test(ch));
    }
    check(!depth);
    reserved.add(fees.at(-1).start);
    paid(first, fees.slice(0, -1), target);
    return first;
  }

  // A checked decoder can have two failure returns. The function
  // pays the two paths separately, returning (0, false) at either one.
  // Its caller tests the flag once and owns both REVERT origins.
  // Keep this case separate from a raw short-circuit in the caller.
  for (const def of model.functions) {
    if (!def.checked) continue;
    const block = def.body, code = raw(block.start, block.end);
    const returns = [...code.matchAll(/\(0, false\)/g)];
    if (returns.length < 2) continue;
    const leaves = returns.map(m => {
      const start = block.start + m.index, end = start + m[0].length;
      return {...before(start), readingStart:project(start), readingEnd:project(end)};
    });
    check(def.checkedExits?.length === def.calls.length);
    for (const start of def.checkedExits) {
      const pair = exits.get(start);
      check(!expected.has(start) && pair?.length === leaves.length);
      for (const [i, loc] of pair.entries()) {
        const leaf = leaves[i];
        const guard = loc.step - leaf.fees.length - 1;
        const branch = rows[guard], test = occurrences.get(guard + ".statement");
        check(leaf.fees.length && branch?.opcode === 0x57 && test && test.start >= block.start &&
          test.end <= leaf.start && test.readingEnd <= leaf.readingStart &&
          (i === 0 || guard > pair[i - 1].step) &&
          rows[loc.step].opcode === 0xfd && loc.precision === "direct" && text(loc) === 'revert hex""' &&
          loc.origins.length === 1 && loc.origins[0].pc === rows[loc.step].pc &&
          loc.origins[0].kind === "operation" && loc.start === start && loc.end === start + 12 &&
          loc.readingStart === project(start));
        const fail = rows[guard + 1], pass = rows[loc.step + 1];
        check(pass && ((fail.pc === branch.pc + 1 && pushedEdge(guard, pass)) ||
          (pass.pc === branch.pc + 1 && pushedEdge(guard, fail))));
        path(guard + 1, loc.step);
        for (const [j, fee] of leaf.fees.entries()) {
          const step = guard + 1 + j, cost = occurrences.get(step + ".resource");
          check(cost?.step === step && cost.precision === "direct" &&
            cost.start === fee.start && cost.end === fee.end &&
            cost.readingStart === leaf.readingStart && cost.readingEnd === leaf.readingEnd &&
            cost.origins.length === 1 && cost.origins[0].pc === rows[step].pc &&
            cost.origins[0].kind === "gas-checkpoint");
        }
      }
      exits.delete(start);
    }
  }

  for (const [at, pair] of exits) {
    if (pair.length === 1) continue;
    const [one, two] = pair;
    check(pair.length === 2 && one.step < two.step && one.end === two.end &&
      one.readingStart === two.readingStart && one.readingEnd === two.readingEnd);
    const failure = before(at);
    // With a deferred memory image, the final, zero-length range
    // belongs to REVERT itself. It has no separate resource link.
    const window = /^memory\(0, (0|[1-9]\d*|x\d+), 0, 0\)$/.exec(failure.fees.at(-1)?.fee);
    if (window) reserved.add(failure.fees.pop().start);
    const prior = exit => occurrences.get((exit.step - failure.fees.length - 1) + ".statement");
    const left = prior(one), right = prior(two);
    const shape = expected.get(at);
    check(left && right && shape?.right === right);
    firstJump = left.step;
    secondJump = right.step;
    firstExit = one.step;
    const op = raw(left.end, left.end + 4), pass = op === " && ";
    const {negate, gap, close, when} = shape;
    // A conjunction passes on true, so the exit is either in a
    // negated true arm or the explicit else arm. A disjunction
    // already means failure and must not acquire a negation.
    const head = negate ? "if !((" : "if (";
    const inner = before(left.start - 1);
    const start = inner.start + 1 - head.length, here = left.readingStart - head.length;
    const rhs = before(right.start);
    const limit = one.end + close.length, readingLimit = one.readingEnd + close.length;
    check((pass ? negate === when : op === " || " && when && !negate) &&
      start >= mainStart && project(start) === here &&
      raw(start, inner.start) === head.slice(0,-1) && full[left.start - 1] === 40 &&
      read(here, left.readingStart) === head &&
      left.end + op.length === rhs.start && read(left.readingEnd, right.readingStart) === op &&
      raw(right.end, failure.start) === gap && read(right.readingEnd, one.readingStart) === gap &&
      raw(one.end,limit) === close && read(one.readingEnd,readingLimit) === close &&
      text(one) === raw(at, one.end) && (failure.fees.length || text(one) === "invalid"));

    let lhs = before(start), target = {readingStart:here, readingEnd:readingLimit - 1};
    if (inner.fees.length) {
      // After a hidden local, GuardSuffix puts the first prices on
      // the entire conjunction or disjunction, inside the branch.
      check(!lhs.fees.length && project(inner.start) === left.readingStart - 1);
      lhs = inner;
      target = {readingStart:left.readingStart - 1, readingEnd:right.readingEnd + 1};
    } else if (!lhs.fees.length) {
      // ReadTest forwards the field, including its prices. The other
      // operand carries the fees up to and including the first jump.
      const comparison = pass ? " == " : " != ";
      const operand = text(left);
      const split = operand.indexOf(comparison);
      check(split > 0 && operand.endsWith(")"));
      const arg = operand.slice(split + comparison.length, -1);
      const end = left.end - 1 - arg.length;
      check(arg && raw(end, left.end - 1) === arg && project(end) === left.readingEnd - 1 - arg.length);
      lhs = before(end);
      target = {readingStart:project(end), readingEnd:left.readingEnd - 1};
      const field = direct(left.step - lhs.fees.length, "value");
      const prefix = before(field.start);
      check(prefix.start === left.start + 1 && raw(field.end, lhs.start) === comparison &&
        raw(field.start, field.end) === text(field) && /^evm\.[a-z0-9]+\(\)$/.test(text(field)) &&
        site(rows[field.step]).name === text(field).slice(4, -2).toUpperCase());
      path(field.step - prefix.fees.length, field.step + 1);
      if (!/^(?:0|[1-9]\d*|0x[1-9a-f][\da-f]*|evm\.not\(0\))$/.test(arg))
        forwardedOperand(field, field.step - prefix.fees.length, left, arg, end, pass);
      paid(field.step - prefix.fees.length, prefix.fees, field);
    }
    predicate(left, lhs.fees, target, pass, one);
    check(predicate(right, rhs.fees, right, pass, two) === one.step + 1);

    const cursor = priceOrder([]), failureSteps = [];
    for (const [i, exit] of pair.entries()) {
      const row = rows[exit.step];
      check(row.gas === 0 && (row.opcode === 0xfe ?
        !window && site(row).name === "INVALID" && text(one) === "invalid" :
        row.opcode === 0xfd && site(row).name === "REVERT" && text(one) === 'revert hex""'));
      path(exit.step - failure.fees.length, exit.step);
      if (window) checkWord(exit.step, 0, window[1]);
      if (row.opcode === 0xfd) checkWord(exit.step, 1, "0");
      direct(exit.step, "statement");
      const steps = paid(exit.step - failure.fees.length, failure.fees, exit);
      // An immutable image can retain a final zero-length memory
      // charge. Its deferred writes have conservative anchors on the
      // empty bytes. A store somewhere before the exit is insufficient.
      let witnessed = false;
      for (const {step} of steps) {
        const value = occurrences.get(step + ".value");
        if (!value?.origins.some(o => o.kind === "byte-writer")) continue;
        const source = rows[step], [o] = value.origins;
        check(window && (source.opcode === 0x52 || source.opcode === 0x39) &&
          value.step === step && value.role === "value" && value.precision === "conservative" &&
          value.origins.length === 1 && o.pc === source.pc && o.hirIndex === source.pc &&
          o.start === source.pc && o.end === source.pc + 1 &&
          value.start === exit.start + 7 && value.end === exit.end &&
          value.readingStart === exit.readingStart + 7 && value.readingEnd === exit.readingEnd);
        witnessed = true;
      }
      check(witnessed === !!window);
      failureSteps.push(...steps);
      if (!i) for (const loc of steps) early.set(loc, cursor);
    }
    const width = negate ? 2 : 1;
    const info = {keyword:"if", pass, when, left:text(left), right:text(right), exits:pair,
      leftSite:left, limit, readingLimit,
      condition:read(here+3, right.readingEnd + width), priced:raw(start+3, right.end + width),
      pcs:pair.map(loc => rows[loc.step].pc), terminal:text(one), paid:failure.fees.length};
    for (const key of [start, left.end + 1, at]) guards.full.set(key, info);
    for (const key of [here, left.readingEnd + 1, one.readingStart]) guards.reading.set(key, info);
    for (const loc of [left, right, ...pair, ...failureSteps]) guards.links.set(loc.id, info);
  }
  if (guards.links.size) {
    const steps = new Set();
    for (const loc of checked) {
      steps.add(loc.step);
      if (loc.role !== "statement") reserved.add(loc.start);
    }
    let previous = -1;
    for (const loc of a.mapping) {
      // Other value links (including delayed byte writers) still undergo
      // the ordinary projection checks. They never authorize a payment.
      if (loc.role === "value" && !checked.has(loc) && !reserved.has(loc.start)) continue;
      if (!steps.has(loc.step) && !reserved.has(loc.start)) continue;
      if (reused.has(loc)) {
        check(previous === loc.step && checked.has(occurrences.get(loc.step + ".resource")));
        continue;
      }
      check(checked.has(loc) && previous < loc.step);
      previous = loc.step;
    }
    model.guards = guards;
  }
  return early;
}

// Closed paths and the guard initializer both map each checkpoint
// to its own token in the canonical attribute.
function checkPricePrefix(formal, resources, visibleLength, count) {
  const cert = formal.certificate;
  const gasProblem = "资源检查点与证书行不一致。";
  const prefix = fileHeader(cert.profile) + "@gas(";
  let pos = prefix.length, words = 0n;
  resources.sort((a, b) => a.step - b.step);
  requireField(formal.text.startsWith(prefix) && resources.length === count && count <= cert.rows.length,
    gasProblem);
  for (const [i, loc] of resources.entries()) {
    const row = cert.rows[i];
    requireField(loc.step === i && loc.start === pos && nat(loc.end) && loc.end > pos &&
      loc.end <= formal.text.length && nat(row.gas) &&
      loc.origins.length === 1 && loc.origins[0].pc === row.pc &&
      loc.origins[0].kind === "gas-checkpoint" &&
      loc.readingStart === 0 && loc.readingEnd === visibleLength, gasProblem);
    const token = formal.text.slice(pos, loc.end);
    if (cert.kind === "linear") {
      words = closedPrice(row, token, words);
      requireField(words !== null, gasProblem);
    } else requireField(token === String(row.gas), gasProblem);
    pos = loc.end;
    if (i + 1 < count) {
      requireField(formal.text.startsWith(", ", pos), gasProblem);
      pos += 2;
    }
  }
  requireField(formal.text.startsWith(") ", pos), gasProblem);
  return pos + 2;
}

const operand = "(?:0|[1-9][0-9]*|x(?:0|[1-9][0-9]*))";
const branchCharge = /^branch\((x(?:0|[1-9]\d*)), (0|[1-9]\d*), (0|[1-9]\d*)\)$/;

// The saved condition is the third result of the preceding pair.
// Index binding sites in source order, including x4..x6 shorthand.
function choiceBits(text) {
  const names = text.matchAll(/^ *let \(x(\d+)(?:, x\d+, |(\.\.))x(\d+)\) = /gm);
  let item = names.next(), current;
  return end => {
    // An operand of the next tuple can carry the deferred charge.
    // Its result names do not exist while its RHS is running.
    const boundary = text.lastIndexOf(";\n", end);
    while (!item.done && item.value.index < boundary) {
      const [, first, range, last] = item.value;
      current = !range || Number(last) === Number(first) + 2 ? "x" + last : undefined;
      item = names.next();
    }
    return current;
  };
}

const exponentCharge = new RegExp("^exponent\\(10, (" + operand + ")\\)$");
const hashCharge = new RegExp("^memory\\(30, (" + operand + "), (" + operand + "), 6\\)$");
const copyCharge = new RegExp("^(reply_range|ranges)\\(3, (" + operand + "), (" + operand + "), (" + operand + "), 3\\)$");
const memoryCharge = new RegExp("^memory\\(3, (" + operand + "), (" + operand + "), ([03])\\)$");

// A forwarded operation still pays its expansion or dynamic fee. The
// certificate records base gas. The link selects the entire fee expression.
function structuredCharge(row, fee) {
  if (!nat(row.gas)) return false;
  const word = s => s.startsWith("x") || (s.length <= 78 && BigInt(s) < 2n ** 256n);
  if (row.opcode === 0x0a) {
    const match = exponentCharge.exec(fee);
    return row.width === 1 && row.gas === 10 && !!match && word(match[1]);
  }
  if (row.opcode === 0x20) {
    const match = hashCharge.exec(fee);
    return row.width === 1 && row.gas === 30 && !!match && word(match[1]) && word(match[2]);
  }
  if (row.opcode === 0x3e || row.opcode === 0x5e) {
    const match = copyCharge.exec(fee);
    return row.width === 1 && row.gas === 3 && !!match &&
      match[1] === (row.opcode === 0x3e ? "reply_range" : "ranges") && match.slice(2).every(word);
  }
  if (![0x37, 0x39, 0x51, 0x52, 0x53].includes(row.opcode)) {
    if (fee === String(row.gas)) return true;
    const paid = branchCharge.exec(fee);
    return !!paid && row.gas > 0 && ((paid[2] === String(row.gas) && paid[3] === "0") ||
      (paid[3] === String(row.gas) && paid[2] === "0"));
  }
  const match = memoryCharge.exec(fee);
  if (!match || row.width !== 1 || row.gas !== 3 || !word(match[1])) return false;
  return row.opcode === 0x37 || row.opcode === 0x39 ? word(match[2]) && match[3] === "3" :
    match[2] === (row.opcode === 0x53 ? "1" : "32") && match[3] === "0";
}

// A frame names the stages used to build a single Error(string) payload.
// The copy form skips @delta. ASCII literals exclude quotes, @ and escapes.
const errorFrame = new RegExp(
  String.raw`@frame\(x(?:0|[1-9]\d*)\) (?<roles>@base @arg @size @data @reload (?<delta>@delta )?@length )` +
  String.raw`revert (?<payload>abi\.error_(?<kind>words|copy)\(buffer, ` +
  String.raw`(?:ascii"[\x20-\x21\x23-\x3f\x41-\x5b\x5d-\x7e]*"|hex"(?:[\da-f]{2})*")\))(?=;|\n|$)`, "y");

// Inline definitions move text, so a cumulative shift no longer suffices.
// Resolve a group of adjacent definitions and its first visible line at a
// time. Each use consumes an earlier definition once. No cycles or repeated
// expansion, even for an untrusted document or a very deep chain of aliases.
function compactProjection(text, expected, conflict, markers, frames) {
  const bytes = encoder.encode(text);
  const positions = new Uint32Array(bytes.length + 1);
  let cursor = 0, output = 0, unit = 0, byte = 0;
  // The codec normally emits ASCII. On non-ASCII input, convert boundaries
  // as the scanner encounters them in source order, before rearranging them.
  function offset(i) {
    if (text.length === bytes.length) return i;
    byte += encoder.encode(text.slice(unit, i)).length;
    unit = i;
    return byte;
  }
  const literal = (start, end) => ({lo: offset(start), hi: offset(end)});
  function copy({lo, hi}) {
    // Zero is reserved for the interiors of erased markers. Empty fragments
    // on either side of a use still record its two exact boundary positions.
    positions[lo] = output + 1;
    for (let i = lo; i < hi; i++) {
      if (bytes[i] !== expected[output]) throw new Error(conflict);
      output++;
      positions[i + 1] = output + 1;
    }
  }

  const definition = /(@inline (x(?:0|[1-9]\d*)) = )([^;"\r\n]+);\n */y;
  const token = /"[^"\n]*"|(?<![\w.])@use\((x(?:0|[1-9]\d*))\)(?![\w.])|@|\bx\d+\b|[;{}]/g;
  const pending = new Map(), names = new Set();
  function expression(start, end) {
    const pieces = [];
    let from = start;
    for (const match of text.slice(start, end).matchAll(token)) {
      if (match[0].startsWith('"')) continue;
      if (match[1]) {
        const value = pending.get(match[1]);
        requireField(value, conflict);
        pending.delete(match[1]);
        const at = start + match.index;
        pieces.push(literal(from, at), value);
        from = at + match[0].length;
      } else {
        requireField(match[0] !== "@" && !names.has(match[0]), conflict);
        if (/[;{}]/.test(match[0])) requireField(!pending.size, conflict);
      }
    }
    pieces.push(literal(from, end));
    return pieces;
  }

  while (cursor < text.length) {
    const at = text.indexOf("@", cursor);
    if (at < 0) break;
    requireField(/^ *$/.test(text.slice(text.lastIndexOf("\n", at) + 1, at)), conflict);
    copy(literal(cursor, at));
    cursor = at;
    if (text.startsWith("@frame(", at)) {
      errorFrame.lastIndex = at;
      const frame = errorFrame.exec(text)?.groups;
      requireField(frame && !!frame.delta === (frame.kind === "words"), conflict);
      const first = offset(at);
      const payload = output + "revert ".length;
      cursor = errorFrame.lastIndex - frame.payload.length - "revert ".length;
      let start = cursor - frame.roles.length;
      for (const word of frame.roles.trimEnd().split(" ")) {
        const {lo, hi} = literal(start, start + word.length);
        positions[lo] = payload + 1;
        positions[hi] = payload + frame.payload.length + 1;
        markers.set(lo, hi);
        markers.set(hi, lo);
        start += word.length + 1;
      }
      const revert = offset(cursor);
      frames.push({first, revert, end: revert + "revert ".length + frame.payload.length});
      continue; // Copy the visible revert and payload as ordinary text.
    }
    do {
      definition.lastIndex = cursor;
      const binding = definition.exec(text);
      requireField(binding && !names.has(binding[2]) && binding[3] === binding[3].trim(), conflict);
      positions[offset(cursor)] = output + 1;
      const start = cursor + binding[1].length;
      names.add(binding[2]);
      pending.set(binding[2], expression(start, start + binding[3].length));
      cursor = definition.lastIndex;
    } while (text.startsWith("@inline ", cursor));
    const newline = text.indexOf("\n", cursor);
    const end = newline < 0 ? text.length : newline;
    const stack = expression(cursor, end);
    requireField(!pending.size, conflict);
    names.clear();
    stack.reverse();
    while (stack.length) {
      const piece = stack.pop();
      if (!Array.isArray(piece)) copy(piece);
      else for (let i = piece.length - 1; i >= 0; i--) stack.push(piece[i]);
    }
    cursor = end;
  }
  copy(literal(cursor, text.length));
  requireField(output === expected.length, conflict);
  return position => positions[position] ? positions[position] - 1 : null;
}

// Branches have distinct metered subexpressions. Some costs are intrinsic
// to primitives, so certificate rows cannot be zipped with printed charges.
// Validate both ends of each span against the exact bytes hidden up to that
// point. Comparing just the span text would confuse two identical arms.
function checkMeteredProjection(formal, body, prefix, requireMeter, visible) {
  const conflict = "高级语言正文与正式文本不一致。";
  requireField(formal.text.startsWith(prefix), conflict);
  const text = formal.text.slice(prefix.length);
  const cuts = [];
  let cursor = 0, byte = prefix.length, hidden = 0;
  const payment = "(?:[0-9]+|branch\\(x[0-9]+, [0-9]+, [0-9]+\\)|exponent\\([0-9]+, " + operand + "\\)|memory\\([0-9]+, " +
    operand + ", " + operand + ", [0-9]+\\)|(?:ranges|reply_range|account_range)\\([0-9]+, " +
    operand + ", " + operand + ", " + operand + ", [0-9]+\\))";
  const meter = "@gas\\(" + payment + "(?:, " + payment + ")*\\) ";
  // The canonical codec hides unit and never return types on loops and functions.
  const result = "(?:(?<=\\bloop)|(?<=^fn f[0-9]+\\([^\\n()]*\\))) -> (?:never|unit)(?= \\{)";
  // Quoted bytes may themselves spell a loop annotation.
  const annotation = new RegExp('"[^"\\n]*"|' + (requireMeter ? meter : meter + "|" + result), "gm");
  const ascii = !/[^\x00-\x7f]/.test(text);
  const unmetered = text.replace(annotation, (attribute, index) => {
    if (attribute.startsWith('"')) {
      requireField(!attribute.includes("@"), conflict);
      return attribute;
    }
    // An erased copy may have arbitrary operands. A forwarded return
    // must copy the very slice it returns, with both offsets zero.
    if (attribute.includes("reply_range(")) {
      const exit = /^(?:return|revert) slice\(evm\.returndata\(\), 0, (x\d+)\)/.exec(
        text.slice(index + attribute.length, index + attribute.length + 80));
      if (exit) {
        const suffix = /[23], [23], reply_range\(3, 0, 0, (x\d+), 3\), 2, [23], memory\(0, 0, \1, 0\)\) $/;
        requireField(suffix.exec(attribute)?.[1] === exit[1], "资源检查点与证书行不一致。");
      }
    }
    byte += ascii ? index - cursor : encoder.encode(text.slice(cursor, index)).length;
    hidden += attribute.length;
    cuts.push({start: byte, end: byte + attribute.length, hidden,
      fee: attribute.startsWith("@gas(") ? attribute.slice(5, -2) : null});
    byte += attribute.length;
    cursor = index + attribute.length;
    return "";
  });
  requireField(!requireMeter || cuts.length > 0, conflict);
  let expand = position => position;
  const markers = new Map(), frames = [];
  if (unmetered.includes("@")) expand = compactProjection(unmetered, visible, conflict, markers, frames);
  else requireField(unmetered === formal.reading, conflict);
  const strip = position => {
    if (!nat(position) || position < prefix.length) return null;
    let lo = 0, hi = cuts.length;
    while (lo < hi) {
      const mid = (lo + hi) >>> 1;
      if (cuts[mid].start < position) lo = mid + 1; else hi = mid;
    }
    const cut = cuts[lo - 1];
    if (cut && position < cut.end) return null;
    return position - prefix.length - (cut?.hidden || 0);
  };
  requireField(body.every(loc => {
    const start = strip(loc.start), end = strip(loc.end);
    if (start == null || end == null) return false;
    // Shared payload coordinates must not authorize a span over several
    // markers or a marker together with one of its invisible fees.
    if (markers.has(start) || markers.has(end)) {
      if (loc.role !== "value" || markers.get(start) !== end || loc.end - loc.start !== end - start)
        return false;
    }
    return expand(start) === loc.readingStart && expand(end) === loc.readingEnd;
  }), "正式文本与阅读位置不一致。");
  const charges = new Map();
  const prices = new RegExp(payment, "g");
  let bits;
  let i = 0;
  for (const cut of cuts) {
    const at = cut.end - prefix.length - cut.hidden;
    while (i < frames.length && frames[i].end <= at) i++;
    const frame = frames[i];
    // Within a frame charges may appear only before a role or the exit.
    if (frame && at > frame.first && at !== frame.revert)
      requireField(markers.get(at) > at, conflict);
    cut.readingStart = expand(at);
    requireField(cut.readingStart != null, conflict);
    if (cut.fee === null) continue;
    // Keep a single cut for body coordinates, but index each price in it.
    // The same grammar recognizes the outer list and each complete item,
    // so commas inside a dynamic charge cannot separate source steps.
    const hasChoice = cut.fee.includes("branch(");
    const bit = hasChoice ? (bits ??= choiceBits(text))(cut.start - prefix.length) : undefined;
    let arm = 0, count = 0, prior;
    // The two arm schedules are adjacent. The paid side changes once,
    // after the last charge of the true arm.
    for (const match of cut.fee.matchAll(prices)) {
      const start = cut.start + 5 + match.index;
      const fee = match[0];
      const info = {end: start + fee.length, fee, readingStart: cut.readingStart};
      const choice = hasChoice && branchCharge.exec(fee);
      if (choice) {
        requireField(choice[1] === bit && (choice[2] === "0") !== (choice[3] === "0") &&
          (arm || prior === "10"), conflict);
        const yes = choice[3] === "0";
        requireField(yes ? arm < 2 : arm === 1 || arm === 2, conflict);
        arm = yes ? 1 : 2;
        info.choice = {bit, yes, count:++count};
      } else if (arm) {
        requireField(arm !== 1, conflict);
        arm = 3;
      }
      charges.set(start, info);
      prior = fee;
    }
    requireField(!hasChoice || arm >= 2, conflict);
  }
  return {project: position => expand(strip(position)), charges, cuts};
}

// Validate both projections before displaying either one. A nested interval
// belongs to the nearest enclosing occurrence. Disallow crossing intervals,
// offsets into the middle of a UTF-8 code point, or out-of-bounds links.
function projection(bytes, locations, start, end) {
  const slice = (a, b) => decoder.decode(bytes.subarray(a, b));
  const boundary = i => i === bytes.length || (bytes[i] & 0xc0) !== 0x80;
  const root = {lo: 0, hi: bytes.length, children: []};
  const stack = [root];
  // Sharing belongs to the document. An active selection can refer to
  // an unmounted section when the user reapplies a source filter.
  const sharedSites = new Map();
  const ordered = [...locations].sort((a, b) => a[start] - b[start] || b[end] - a[end]);
  for (const loc of ordered) {
    const lo = loc[start], hi = loc[end];
    requireField(nat(lo) && nat(hi) && lo < hi && hi <= bytes.length, "高级文本位置越界。");
    while (lo >= stack.at(-1).hi) stack.pop();
    const parent = stack.at(-1);
    requireField(hi <= parent.hi, "高级文本位置交叉。");
    requireField(boundary(lo) && boundary(hi), "高级文本位置不是 UTF-8 字符边界。");
    if (parent.loc && parent.lo === lo && parent.hi === hi && parent.loc.role === loc.role &&
        parent.loc.start === loc.start && parent.loc.end === loc.end) {
      if (!parent.shared) {
        parent.shared = [parent.loc];
        sharedSites.set(parent.loc.id, parent.shared);
      }
      parent.shared.push(loc);
      sharedSites.set(loc.id, parent.shared);
      continue;
    }
    const child = {lo, hi, loc, children: []};
    parent.children.push(child);
    stack.push(child);
  }
  // A branch can occupy thousands of DOM nodes. Only highlight its
  // first or last line, keeping both endpoints in UTF-8 byte offsets.
  function lines(start, end) {
    const part = bytes.subarray(start, end);
    let first = part.indexOf(10), last = first, count = 1;
    for (let i = first; i >= 0; i = part.indexOf(10, i + 1)) {
      last = i;
      count++;
    }
    return {count, firstEnd: first < 0 ? end : start + first, lastStart: start + last + 1};
  }
  return {root, slice, boundary, lines, bytes, sharedSites};
}

// A first-iteration operand can supplement a stable use of the same kind.
// These labels describe operands, independent of ABI type suggestions.
const operandUses = {
  signed: ["有符号运算", "evm.slt", "evm.sgt", "evm.sdiv", "evm.smod"],
  unsigned: ["无符号运算", "<", ">", "<=", ">=", "/", "%"],
  arithmetic: ["算术", "+", "-", "*"],
  zero: ["与零比较", "==", "!=", "<", ">", "<=", ">="],
  modular: ["模运算", "evm.addmod", "evm.mulmod"],
  stored: ["存储写入值", "evm.sstore", "evm.tstore"],
  gas: ["调用 gas", "evm.call_into", "evm.callcode_into", "evm.delegatecall_into", "evm.staticcall_into"],
  account: ["账户", "evm.call_into", "evm.callcode_into", "evm.delegatecall_into", "evm.staticcall_into",
    "evm.balance", "evm.extcodesize", "evm.extcodehash", "evm.accountCode", "evm.selfdestruct"],
  value: ["调用金额", "evm.call_into", "evm.callcode_into", "evm.create_from", "evm.create2_from"],
  mappingKey: ["映射键", "slot.mapping"],
  index: ["索引", "slot.array", "abi.element"],
  slot: ["存储槽", "evm.sload", "evm.sstore", "evm.tload", "evm.tstore"]
};

// Match the root of the actual projected expression. An operator on a
// nested operand cannot establish the role of its parent. The use
// records the displayed comparison after any guard inversion.
function displayedOperation(term, op) {
  const open = term.indexOf("(");
  if (open < 0 || !term.endsWith(")")) return;
  let found = open ? term.slice(0, open) : "";
  let depth = 0, quoted = false;
  for (let i = open; i < term.length; i++) {
    const ch = term[i];
    if (ch === '"') quoted = !quoted;
    if (quoted) continue;
    if (ch === "(") depth++;
    if (ch === ")" && --depth === 0 && i + 1 !== term.length) return;
    if (!open && depth === 1 && ch === " ") {
      const token = /^ (==|!=|<=|>=|[<>+*/%-]) /.exec(term.slice(i, i + 4));
      if (!token) continue;
      if (found || i === 1 || i + token[0].length >= term.length - 1) return;
      found = token[1];
    }
  }
  if (quoted || depth) return;
  if (found === op) return found;
  if (op === "+" && (found === "abi.ceil32" || found === "abi.dynamic_size")) return found;
}

function selectorOperation(reading, layout) {
  // Check the claimed key at its own comparison, never search the body
  // for a matching string. Small uint256 literals may be decimal.
  const test = reading.slice(layout.readingStart, layout.readingEnd);
  const literal = /^\((0x[\da-f]+|\d+) ([!=]=) | ([!=]=) (0x[\da-f]+|\d+)\)$/.exec(test);
  if (literal && Number(literal[1] ?? literal[4]) === Number(layout.selector))
    return displayedOperation(test, literal[2] ?? literal[3]);
}

// Layouts are optional observations. Only enable links with intact ranges in
// both renderings. Never derive a PC, a source occurrence or a name from them.
function inferredLayouts({a, full, reading, guards}, project) {
  if (!Array.isArray(a.layouts)) return [];
  const inside = (view, start, end) => nat(start) && nat(end) && start < end &&
    end <= view.root.hi && view.boundary(start) && view.boundary(end);
  const corresponding = item => item && inside(full, item.start, item.end) &&
    inside(reading, item.readingStart, item.readingEnd) &&
    project(item.start) === item.readingStart && project(item.end) === item.readingEnd;
  const positioned = item => {
    if (!corresponding(item)) return false;
    // A condition may contain @use. The expanded bytes have already been
    // compared and its two endpoints checked against this exact occurrence.
    const source = full.slice(item.start, item.end);
    return /@(?:use\(|inline )/.test(source) || source === reading.slice(item.readingStart, item.readingEnd);
  };
  const optional = n => n == null || nat(n);
  const field = f => f && nat(f.offset) && typeof f.candidate === "string" &&
    optional(f.local) && optional(f.bits);
  const member = f => field(f) &&
    (["start","end","readingStart","readingEnd"].every(k => !Object.hasOwn(f, k)) || positioned(f));
  const param = p => positioned(p) && field(p) && nat(p.word) && p.offset === 4 + p.word * 32 &&
    ["word", "array", "bytes", "tuple", "unknown"].includes(p.kind) &&
    optional(p.base) && optional(p.length) && optional(p.stride) &&
    (p.lengthRead === undefined || (["bytes", "array"].includes(p.kind) && positioned(p.lengthRead))) &&
    Array.isArray(p.fields) && p.fields.every(member) &&
    (p.elementFields === undefined || (p.kind === "array" && p.stride > 32 && p.stride % 32 === 0 &&
      Array.isArray(p.elementFields) && p.elementFields.every(f =>
        member(f) && f.offset < p.stride && f.offset % 32 === 0))) &&
    (p.kind !== "bytes" || !p.fields.length ||
      (p.stride === 1 && p.fields.every(f => f.offset >= 32 && f.offset % 32 === 0))) &&
    (p.kind !== "array" || !p.fields.length ||
      (p.stride > 32 && p.stride % 32 === 0 && p.fields.every(f => f.offset >= 32 && f.offset % 32 === 0))) &&
    Array.isArray(p.evidence) &&
    p.evidence.every(e => typeof e === "string");
  // Whole arms may contain gas markers and definitions that disappear
  // in the reading. Check the endpoints against the validated projection
  // and require every advertised head to belong to this same interval.
  // A merged guard can put the selector at the head of its own arm.
  // A full arm begins at a line's first token (including any meters)
  // and ends at the first dedent, or at EOF for top-level sequences.
  function wholeTail({bytes}, start, end) {
    const line = bytes.subarray(0, start).lastIndexOf(10) + 1;
    if (bytes[start] === 32 || bytes.subarray(line, start).some(c => c !== 32)) return false;
    const indent = start - line;
    if (!indent) return end === bytes.length;
    for (let at = start; at < end;) {
      const eol = bytes.indexOf(10, at);
      if (eol < 0 || eol > end) return false;
      at = eol + 1;
      while (bytes[at] === 32) at++;
      const next = at - eol - 1;
      if (eol === end) return next + 2 === indent && bytes[at] === 125;
      if (next < indent) return false;
    }
    return false;
  }
  let loads;
  function headLoad(p) {
    if (!loads) {
      loads = new Map();
      for (const loc of a.mapping) {
        if (loc.role !== "value" || loc.precision !== "direct") continue;
        const row = a.formal.certificate.rows[loc.step];
        if (row.opcode === 0x35 && loc.origins.length === 1 &&
            loc.origins[0].pc === row.pc && loc.origins[0].kind === "operation") loads.set(loc.start, loc);
      }
    }
    const loc = loads.get(p.start);
    return loc && loc.end === p.end && loc.readingStart === p.readingStart && loc.readingEnd === p.readingEnd &&
      reading.slice(p.readingStart, p.readingEnd) === "abi.head(" + p.word + ")";
  }
  function validArm(f) {
    const b = f.branch;
    if (!corresponding(b) || !f.params.every(p => b.start <= p.start && p.end <= b.end &&
        b.readingStart <= p.readingStart && p.readingEnd <= b.readingEnd)) return false;
    const gate = guards?.reading.get(f.readingEnd + 1);
    const opening = guards?.reading.get(b.readingStart);
    if (!gate) return f.end <= b.start && f.readingEnd <= b.readingStart &&
      (!opening || !!selectorOperation(reading, f));
    // joinedGuards has verified the two JUMPIs and the shared exit.
    // Match its exact left operand, in both views, with this selector.
    const test = gate.left;
    const first = gate.leftSite;
    return !b.shared && b.start < f.start && f.end < b.end &&
      opening === gate && guards.full.get(f.end + 1) === gate &&
      f.start === first.start && f.end === first.end &&
      f.readingStart === first.readingStart && f.readingEnd === first.readingEnd &&
      reading.slice(f.readingStart, f.readingEnd) === test && full.slice(f.start, f.end) === test &&
      selectorOperation(reading, f) === (gate.pass ? "==" : "!=") &&
      gate.limit < b.end && gate.readingLimit < b.readingEnd &&
      f.params.every((p, i) => (!i || f.params[i - 1].word < p.word) && gate.limit < p.start &&
        gate.readingLimit < p.readingStart && headLoad(p)) &&
      wholeTail(full, b.start, b.end) && wholeTail(reading, b.readingStart, b.readingEnd);
  }
  // Recheck polarity and the exact constant operand of the outer
  // comparison. Construct the allowed spellings from a 256-bit value.
  function checkedBound(b) {
    if (!corresponding(b) || !["<",">","<=",">="].includes(b.operation) ||
        typeof b.wordFirst !== "boolean" || typeof b.below !== "boolean" ||
        typeof b.exclusive !== "string" || !/^[1-9]\d{0,77}$/.test(b.exclusive)) return;
    const n = BigInt(b.exclusive);
    if (n >= 1n << 256n || (b.operation.startsWith("<") === b.wordFirst) !== b.below) return;
    const k = n - (b.below === b.operation.endsWith("=") ? 1n : 0n);
    const term = reading.slice(b.readingStart, b.readingEnd);
    if (displayedOperation(term, b.operation) !== b.operation) return;
    const matches = word => b.wordFirst ? term.endsWith(" " + b.operation + " " + word + ")") :
      term.startsWith("(" + word + " " + b.operation + " ");
    const literal = x => x < 65536n ? String(x) : "0x" + x.toString(16);
    if (matches(literal(k)) || matches("evm.not(" + literal(BigInt.asUintN(256, ~k)) + ")")) return b;
    // A shifted literal can retain several significant bytes. Extract
    // just the edge operand, then require its complete spelling at the
    // outer comparison. Bound both inputs before doing BigInt arithmetic.
    const operand = b.wordFirst ? term.slice(term.lastIndexOf("("), -1) :
      term.slice(1, term.indexOf(")") + 1);
    const shift = /^\((0x[0-9a-f]{1,64}|\d{1,5}) << (0|[1-9]\d{0,2})\)$/.exec(operand);
    if (!shift || !matches(operand)) return;
    const value = BigInt(shift[1]), bits = BigInt(shift[2]);
    if (shift[1] === literal(value) && bits < 256n && BigInt.asUintN(256, value << bits) === k) return b;
  }
  const againstZero = (u, word) => {
    const term = reading.slice(u.readingStart, u.readingEnd);
    // Only an outer comparison can isolate zero. Keep both forms
    // of each boundary and verify the recorded operator separately.
    if (u.role === "zero") {
      // When the original load is still visible, check the word too.
      // A matching comparator on another argument is insufficient.
      const direct = /^\(abi\.head\((\d+)\) (?:[<>]=?|[!=]=) [01]\)$/.exec(term) ||
        /^\([01] (?:[<>]=?|[!=]=) abi\.head\((\d+)\)\)$/.exec(term);
      if (direct && direct[1] !== String(word)) return false;
      if (u.operation === "<" || u.operation === ">=")
        return /^\(0 (?:<|>=) | (?:<|>=) 1\)$/.test(term);
      if (u.operation === ">" || u.operation === "<=")
        return /^\(1 (?:>|<=) | (?:>|<=) 0\)$/.test(term);
      return /^\(0 [!=]= | [!=]= 0\)$/.test(term);
    }
    return ["evm.sgt", "evm.slt"].includes(u.operation) &&
      (term.startsWith(u.operation + "(0, ") || (term.startsWith(u.operation + "(") && term.endsWith(", 0)")));
  };
  function numericSupport(candidate, links) {
    const uses = links.filter(u => !u.comparisonOnly);
    const different = (u, v) => (u.start !== v.start || u.end !== v.end) &&
      (u.readingStart !== v.readingStart || u.readingEnd !== v.readingEnd);
    if (candidate === "int256")
      return uses.every(u => ["zero", "signed"].includes(u.role)) &&
        uses.some(u => u.role === "signed" && againstZero(u) &&
          uses.some(v => v.role === "zero" && ["==", "!="].includes(v.operation) && different(u, v)));
    if (candidate !== "uint256" || uses.some(u => ["signed", "account", "slot"].includes(u.role)))
      return false;
    return uses.some(u => uses.some(v => different(u, v) && (
      (u.role === "unsigned" && (["arithmetic", "value", "stored"].includes(v.role) ||
        (["mappingKey", "zero"].includes(v.role) && ["/", "%"].includes(u.operation)))) ||
      (u.role === "modular" && v.role === "arithmetic") ||
      (u.role === "value" && ["arithmetic", "zero"].includes(v.role))
    )));
  }
  function initialOperand(input, word) {
    if (!corresponding(input)) return false;
    const value = reading.slice(input.readingStart, input.readingEnd);
    if (!/^x\d+$/.test(value) && value !== "abi.head(" + word + ")") return false;
    // A different occurrence of the same name, including its declaration
    // on the left of the assignment, is not the loop's incoming value.
    const start = reading.bytes.subarray(0, input.readingStart).lastIndexOf(10) + 1;
    const prefix = reading.slice(start, input.readingStart).trimStart();
    const end = reading.bytes[input.readingEnd];
    return prefix.startsWith("mut ") && prefix.includes(" = ") &&
      (prefix.endsWith(" = ") || prefix.endsWith(" = (") || prefix.endsWith(", ")) &&
      (end === 41 || end === 44 || end === 59);
  }
  function withUses(p) {
    // A paid byte count is bounded only in the corresponding entry
    // profile. Stale copies must not supply a type in a different one.
    if (p.evidence.includes("paidCopy") &&
        (a.versions.profile !== "evm64" || p.kind !== "array" || p.stride !== 32 ||
         !p.lengthRead || !["head","length","copy","index"].every(e => p.evidence.includes(e)))) {
      const stale = new Set(["paidCopy","mask","validated","boolean","signextend","leftAligned"]);
      p = {...p, bits:null, candidate:p.kind === "array" ? "unknown[]" : "unknown",
        evidence:p.evidence.filter(e => !stale.has(e))};
    }
    // A full-word numerical candidate without a width check needs
    // independent operand evidence and an explicit inference marker.
    if (p.kind === "word" && p.bits == null && ["int256", "uint256"].includes(p.candidate) &&
        !p.evidence.includes("byUse")) p = {...p, candidate:"unknown"};
    if (p.uses === undefined && p.upperBound === undefined && !p.evidence.includes("byUse")) return p;
    const uses = [];
    if (Array.isArray(p.uses)) for (const use of p.uses) {
      if (use && typeof use.role === "string" && Object.hasOwn(operandUses, use.role) &&
          operandUses[use.role].indexOf(use.operation) > 0 && corresponding(use) &&
          !uses.some(other => other.role === use.role && !!other.loopInput === !!use.loopInput)) {
        // A changing register witnesses the argument only on entry. A
        // separate, stable site must support its numeric interpretation.
        if (Object.hasOwn(use, "loopInput")) {
          const input = use.loopInput;
          if (p.candidate !== "uint256" || !p.evidence.includes("byUse") ||
              !["unsigned", "arithmetic"].includes(use.role) || uses.some(other => other.loopInput) ||
              !initialOperand(input, p.word) || input.start === use.start || input.readingStart === use.readingStart) continue;
        }
        const term = reading.slice(use.readingStart, use.readingEnd);
        const visible = displayedOperation(term, use.operation);
        // A loop register can start at zero and change on later trips.
        // Keep a link to the equality, with no zero or type evidence.
        const comparisonOnly = use.role === "zero" && !againstZero(use, p.word);
        if (comparisonOnly) {
          // Inlining may expose the original load on either side. A
          // comparison with a different head cannot stand in for it.
          const head = /^\(x\d+ [!=]= abi\.head\((\d+)\)\)$/.exec(term) ||
            /^\(abi\.head\((\d+)\) [!=]= x\d+\)$/.exec(term);
          if (head ? head[1] !== String(p.word) : !/^\(x\d+ [!=]= x\d+\)$/.test(term)) continue;
        }
        if (visible) uses.push({...use, visible, comparisonOnly});
      }
    }
    const upperBound = checkedBound(p.upperBound);
    if (p.evidence.includes("byUse") &&
        (p.kind !== "word" || p.bits != null || p.upperBound ||
         p.evidence.some(e => !["head","conditional","byUse","nonzero","arithmetic"].includes(e)) ||
         p.evidence.includes("nonzero") !== p.evidence.includes("arithmetic") ||
         uses.length !== p.uses?.length || !numericSupport(p.candidate, uses))) {
      return {...p, uses, upperBound, candidate:"unknown", evidence:p.evidence.filter(e => e !== "byUse")};
    }
    return {...p, uses, upperBound};
  }
  return a.layouts.filter(f => positioned(f) && typeof f.selector === "string" &&
    /^0x[0-9a-f]{8}$/.test(f.selector) && Array.isArray(f.params) && f.params.every(param))
    .map(f => ({...f, params: f.params.map(withUses), branch: validArm(f) ? f.branch : undefined}));
}

// Only use the conditional fees paired with this exact test. The budget
// starts after its unconditional jump. A zero on the inactive arm cannot
// consume gas or move the first failing checkpoint.
function choicePreview(model, selected) {
  const arms = [[], []], total = [0, 0];
  const rows = model.a.formal.certificate.rows;
  for (let step = selected.test.step + 1; step < rows.length; step++) {
    const fee = model.choiceLinks.get(step + ".resource");
    if (fee?.test !== selected.test) break;
    const arm = fee.yes ? 0 : 1;
    total[arm] += fee.cost;
    if (!nat(total[arm]) || arms[arm].length >= 64 || fee.bit !== selected.bit) return;
    arms[arm].push({pc:rows[step].pc, cost:fee.cost});
  }
  if (!total[0] || !total[1]) return;
  const panel = element("details", "fee-preview");
  panel.append(element("summary", "", "试算 " + selected.bit + " 的两条路径"));
  let arm = selected.yes ? 0 : 1;
  const switches = element("div", "fee-switch");
  const paths = total.map((sum, i) => button((i ? "假" : "真") + " · " + sum + " gas", "", () => {
    arm = i;
    update();
  }));
  switches.append(...paths);
  const budget = element("input"), value = element("output");
  budget.type = "range";
  budget.min = "0";
  budget.max = String(Math.max(...total));
  budget.value = String(total[arm]);
  budget.setAttribute("aria-label", "本组条件费用开始时的 gas");
  const label = element("label", "fee-budget", "进入本组时");
  label.append(budget, value);
  const list = element("div", "fee-list"), status = element("p", "fee-status");
  status.setAttribute("role", "status");
  function update() {
    paths.forEach((b, i) => b.setAttribute("aria-pressed", String(i === arm)));
    let left = budget.valueAsNumber, failed;
    value.textContent = left + " gas";
    list.replaceChildren();
    for (const row of arms[arm]) {
      const paid = !failed && row.cost <= left;
      const cell = element("span", failed ? "skipped" : paid ? "paid" : "failed");
      cell.append(element("small", "", "PC " + row.pc), element("b", "", String(row.cost)));
      cell.title = "PC " + row.pc + " · " + row.cost + " gas · " +
        (failed ? "尚未执行" : paid ? "可以支付" : "余额不足");
      list.append(cell);
      if (paid) left -= row.cost;
      else if (!failed) failed = row;
    }
    status.textContent = failed ?
      "PC " + failed.pc + " 需要 " + failed.cost + " gas，余 " + left + "，支付失败。" :
      "本组付完，剩余 " + left + " gas。";
    status.append(element("span", "", failed ? "普通子调用返还 0 gas。" : "前后指令另计。"));
  }
  budget.oninput = update;
  panel.append(switches, label, list, status);
  panel.ontoggle = () => {
    if (!panel.open || !panel.isConnected) return;
    const pane = panel.closest(".trace-detail");
    pane.scrollTop = Math.max(0, panel.offsetTop - 4);
  };
  update();
  return panel;
}

// A missing arm must not make another comparison look unique. Count
// the original records, then use only the checked paired branch. Different
// selectors may legitimately share a body.
function exactEntry(model, key) {
  if (!/^0x[0-9a-fA-F]{8}$/.test(key)) return;
  const selector = key.toLowerCase();
  const layout = model.layouts?.find(item => item.selector === selector);
  if (!layout?.branch || model.a.layouts.filter(item =>
    typeof item?.selector === "string" && item.selector.toLowerCase() === selector).length !== 1) return;
  if (selectorOperation(model.reading, layout)) return selector;
}

function entryLink(model) {
  const url = new URL(location.href), params = url.searchParams;
  const inputs = params.getAll("example").length + params.getAll("source").length;
  if (!inputs) return;
  const requested = params.getAll("entry");
  const explicit = inputs === 1 && !params.has("address") && params.getAll("context").length <= 1;
  const selector = explicit && requested.length === 1 ? exactEntry(model, requested[0]) : undefined;
  const notice = $("entry-notice");
  notice.hidden = !requested.length || !!selector;
  if (!explicit) return;
  // URLSearchParams.set would re-encode the user's source and other
  // fields. Preserve those verbatim, including escaped whitespace.
  const fields = url.search.slice(1).split("&").filter(field => !new URLSearchParams("&" + field).has("entry"));
  return {
    selector,
    select(key) {
      if (url.href !== location.href) return;
      const selected = exactEntry(model, key);
      url.search = (selected ? [...fields, "entry=" + selected] : fields).join("&");
      if (url.href !== location.href) history.replaceState(history.state, "", url);
      this.selector = selected;
      notice.hidden = true;
    }
  };
}

// Descend through the same disjoint sibling ranges used by renderFormal.
// Between two children the renderer appends a single text node. Only that
// node's prefix needs to be converted from UTF-8 bytes to a DOM character count.
function layoutRange(view, code, elements, start, end) {
  function point(offset, last) {
    const byte = last ? offset - 1 : offset;
    let span = view.root;
    while (true) {
      const children = span.children;
      let lo = 0, hi = children.length;
      while (lo < hi) {
        const mid = (lo + hi) >>> 1;
        if (children[mid].hi <= byte) lo = mid + 1; else hi = mid;
      }
      if (children[lo]?.lo <= byte) {
        span = children[lo];
        continue;
      }
      const prev = children[lo - 1];
      const node = prev ? elements.get(prev.loc.id).nextSibling :
        (span.loc ? elements.get(span.loc.id) : code).firstChild;
      return [node, view.slice(prev?.hi ?? span.lo, offset).length];
    }
  }
  const target = new Range();
  target.setStart(...point(start, false));
  target.setEnd(...point(end, true));
  return target;
}

const abiEvidence = {
  head: "读头部", mask: "掩码", boolean: "转为 0 或 1", base: "动态偏移",
  validated: "与规范编码比较", nonzero: "非零检测", arithmetic: "原值参与算术",
  signextend: "符号扩展", leftAligned: "高位掩码",
  length: "读长度", bounds: "边界检查", copy: "复制", paidCopy: "复制范围受入口 gas 限制", index: "索引",
  fields: "字段偏移", conditional: "分支内读取", conflict: "证据冲突"
};

// A signature is an independent dictionary hint. Only align one-word heads
// with a complete, ordered set of observed reads. Fixed arrays and tuples
// can span multiple words, so never infer a slot index by splitting them.
function signatureTypes(signature, params) {
  const args = signature.slice(signature.indexOf("(") + 1, -1);
  if (/[()]|\[\d|\]\[/.test(args)) return null;
  const types = args ? args.split(",") : [];
  if (types.length !== params.length) return null;
  const compatible = params.every((p, i) => {
    if (p.word !== i || p.offset !== 4 + 32 * i || !p.evidence.includes("head") ||
        p.evidence.includes("conflict") || (p.kind !== "bytes" && p.fields.length) ||
        p.elementFields?.length) return false;
    const type = types[i];
    if (p.kind === "bytes")
      return (type === "bytes" || type === "string") && p.candidate === "bytes" && p.stride === 1;
    const array = type.endsWith("[]");
    if (array ? p.kind !== "array" || p.stride !== 32 :
        p.kind !== "word" || p.base != null || p.length != null || p.stride != null) return false;
    const base = array ? type.slice(0, -2) : type;
    const integer = /^u?int([1-9]\d{0,2})$/.exec(base);
    const fixed = /^bytes([1-9]|[12]\d|3[0-2])$/.exec(base);
    const width = integer ? Number(integer[1]) : base === "address" ? 160 : fixed ? Number(fixed[1]) * 8 : null;
    if (width == null ? base !== "bool" : width > 256 || width % 8 !== 0) return false;
    if ((p.bits != null && p.bits !== width) || (p.evidence.includes("boolean") && base !== "bool")) return false;
    // A 160-bit mask does not distinguish address from uint160.
    // Keep the observed spelling and show a dictionary match separately.
    if (base === "uint160" && p.bits === 160 && p.candidate === (array ? "address[]" : "address")) return true;
    return p.candidate === type || p.candidate === (array ? "unknown[]" : "unknown");
  });
  return compatible ? types : null;
}

function resetLayouts() {
  CSS.highlights?.delete("abi-target");
  $("abi-layouts").hidden = $("toggle-abi").hidden = true;
  $("toggle-abi").setAttribute("aria-expanded", "false");
  $("toggle-abi").onclick = $("abi-jump").onclick = $("abi-selector").onchange = null;
  $("abi-jump").removeAttribute("aria-current");
  $("abi-selector").replaceChildren();
  $("abi-branch").replaceChildren();
  $("abi-signatures").replaceChildren();
  $("abi-rows").replaceChildren();
}

// The two inspectors share the available height. Neither covers the code.
function showSource(open) {
  if (open) {
    $("abi-layouts").hidden = true;
    $("toggle-abi").setAttribute("aria-expanded", "false");
  }
  $("source-panel").hidden = !open;
  $("toggle-source").setAttribute("aria-expanded", String(open));
}

function mountLayouts(model, elements, isFull, termHelp, signal, sections) {
  const {layouts} = model;
  if (!layouts?.length) return;
  const panel = $("abi-layouts"), toggle = $("toggle-abi"), code = $("formal-code");
  const selector = $("abi-selector"), jump = $("abi-jump"), rows = $("abi-rows");
  toggle.hidden = false;
  toggle.setAttribute("aria-label", "推断的 ABI 布局，共 " + layouts.length + " 个选择器");
  $("abi-count").textContent = "(" + layouts.length + ")";
  for (const layout of layouts) selector.append(new Option(layout.selector, layout.selector));
  let active;
  const signatures = new Map();
  const typeCells = [];
  let requested = false;

  function showSignatures() {
    const layout = layouts[selector.selectedIndex];
    const candidates = signatures.get(layout.selector);
    const info = $("abi-signatures");
    for (const cell of typeCells) cell.querySelector(".abi-suggestion")?.remove();
    info.replaceChildren();
    if (candidates === undefined) info.textContent = "正在查询签名字典…";
    else if (candidates === null) info.textContent = "签名字典暂不可用，仅显示代码推断。";
    else if (candidates.length) {
      const types = candidates.length === 1 ? signatureTypes(candidates[0], layout.params) : null;
      info.textContent = candidates.length > 1 ? "签名字典命中多个候选，选择器碰撞，未补全类型。" :
        types ? "本地签名字典候选 · Keccak 前 4 字节匹配，仍可能碰撞" :
          "签名字典候选 · 选择器可能碰撞，类型或布局无法对应，未补全类型。";
      for (const signature of candidates) info.append(element("code", "", signature));
      types?.forEach((type, i) => {
        if (layout.params[i].candidate !== type)
          typeCells[i].append(element("small", "abi-suggestion", "字典建议 " + type));
      });
    }
  }

  async function lookupSignatures() {
    const keys = [...new Set(layouts.map(layout => layout.selector))];
    for (let first = 0; first < keys.length; first += 64) {
      const batch = keys.slice(first, first + 64);
      try {
        const response = await fetch("/api/signatures?selectors=" + batch.join(","),
          {signal, mode: "same-origin", redirect: "error"});
        if (!response.ok) throw new Error("signature lookup failed");
        const result = await response.json();
        for (const key of batch) {
          const entries = result[key] ?? [];
          const valid = Array.isArray(entries) && entries.every(s =>
            typeof s === "string" && /^[A-Za-z_$][\w$]*\([\w$()[\],]*\)$/.test(s));
          signatures.set(key, valid ? [...new Set(entries)] : null);
        }
      } catch {
        for (const key of batch) signatures.set(key, null);
      }
      if (signal.aborted) return;
      for (const option of selector.options) {
        const list = signatures.get(option.value);
        if (list?.length) option.textContent = option.value + " · " +
          (list.length === 1 ? list[0].split("(")[0] + "（候选）" : list.length + " 个候选");
        if (list?.length === 1) sections?.rename(option.value, list[0].split("(")[0] + "（候选）");
      }
      showSignatures();
    }
  }

  function clear() {
    active?.button.removeAttribute("aria-current");
    active = null;
    CSS.highlights?.delete("abi-target");
  }

  function locate(item, button, navigate = true, scoped = false) {
    termHelp.close();
    clear();
    sections?.reveal(item, scoped);
    button.setAttribute("aria-current", "true");
    const view = sections?.view || (isFull() ? model.full : model.reading);
    const target = isFull() ? layoutRange(view, code, elements, item.start, item.end) :
      layoutRange(view, code, elements, item.readingStart, item.readingEnd);
    active = {item, button, target};
    if (CSS.highlights) CSS.highlights.set("abi-target", new Highlight(target));
    if (!navigate) return;
    revealText(code, target.getClientRects()[0], true);
    $("formal-panel").scrollIntoView({block: "nearest"});
  }

  function readLink(item, label, title, scoped = false) {
    const link = button(label + " ↗", "", () => locate(item, link, true, scoped));
    link.title = title;
    link.setAttribute("aria-controls", "formal-code");
    return link;
  }

  // These are conditional observations only. Keep them out of
  // signature matching and out of the primary type cell.
  function elementCondition(p, params) {
    const hint = p.ifLengthsFit64;
    if (!hint || typeof hint.candidate !== "string" || p.kind !== "array" || p.stride !== 32 ||
        p.candidate !== "unknown[]" || p.bits != null || p.evidence.includes("conflict") ||
        !Array.isArray(hint.words) || !hint.words.length || hint.words.length > 16) return;
    const integer = /^u?int([1-9]\d{0,2})\[\]$/.exec(hint.candidate);
    if (integer ? Number(integer[1]) >= 256 || Number(integer[1]) % 8 !== 0 :
        !/^(?:address|bool|bytes(?:[1-9]|[12]\d|3[01]))\[\]$/.test(hint.candidate)) return;
    const arrays = params.filter(a => (a.kind === "array" && a.stride === 32 ||
        a.kind === "bytes" && a.stride === 1) && !a.evidence.includes("conflict") &&
      ["head", "length", "copy"].every(e => a.evidence.includes(e)));
    if (!arrays.includes(p) || arrays.length !== hint.words.length ||
        arrays.some((a, i) => !a.lengthRead || a.word !== hint.words[i] ||
          (i && arrays[i - 1].word >= a.word))) return;
    const note = element("small", "abi-condition", "若 ");
    arrays.forEach((a, i) => {
      if (i) note.append("、");
      note.append(readLink(a.lengthRead, "arg" + a.word, "定位 arg" + a.word + " 的长度读取"));
    });
    note.append(arrays.length === 1 ? " 的长度小于 2⁶⁴，" : " 的长度均小于 2⁶⁴，");
    note.append("元素用法符合 ", element("code", "", hint.candidate));
    if (hint.candidate === "address[]") note.append(" 或 ", element("code", "", "uint160[]"));
    return note;
  }

  function showBranch(arm) {
    const controls = $("abi-branch");
    controls.replaceChildren();
    if (!arm) return;
    const a = model.full.lines(arm.start, arm.end);
    const b = model.reading.lines(arm.readingStart, arm.readingEnd);
    if (a.firstEnd <= arm.start || b.firstEnd <= arm.readingStart ||
        a.lastStart >= arm.end || b.lastStart >= arm.readingEnd) return;
    const first = {...arm, end: a.firstEnd, readingEnd: b.firstEnd};
    const last = {...arm, start: a.lastStart, readingStart: b.lastStart};
    const shared = arm.shared === true;
    const heading = shared ? "共用正文 " : "分支正文 ";
    controls.append(element("span", "", heading + b.count.toLocaleString("zh-CN") + " 行"),
      readLink(first, "开头", "定位正文首行"));
    if (a.count > 1 || b.count > 1) controls.append(readLink(last, "末尾", "定位正文末行"));
    controls.append(element("span", "", shared ? "其他路径也可能进入这里" : "分支外可能还有共用逻辑"));
  }

  function showParams() {
    const layout = layouts[selector.selectedIndex];
    showBranch(layout.branch);
    rows.replaceChildren();
    typeCells.length = 0;
    $("abi-params").scrollTop = 0;
    $("abi-words").textContent = "(" + layout.params.length + ")";
    $("abi-empty").hidden = !!layout.params.length;
    rows.closest("table").hidden = !layout.params.length;
    for (const p of layout.params) {
      const row = element("tr");
      const key = element("th");
      key.scope = "row";
      const link = readLink(p, "arg" + p.word, "定位参数读取");
      key.append(link, element("small", "", "+" + p.offset + (p.local == null ? "" : " · x" + p.local)));
      const type = element("td");
      typeCells.push(type);
      type.append(element("code", "", p.candidate));
      const shape = p.kind === "array" ? "数组" : p.kind === "tuple" ? "元组 / 结构体" :
        p.kind === "bytes" ? "字节串" : "";
      if (shape) type.append(element("small", "", shape));
      if (p.evidence.includes("byUse"))
        type.append(element("small", "", "按原值的运算推断，位宽未校验"));
      if (p.candidate === "bytes" && p.stride === 1)
        type.append(element("small", "", "也兼容 string"));
      if (p.bits === 160 && ["address", "address[]"].includes(p.candidate))
        type.append(element("small", "", p.kind === "array" ? "也兼容 uint160[]" : "也兼容 uint160"));
      if (!p.evidence.includes("validated") && !p.evidence.includes("conflict") &&
          (p.bits != null || p.evidence.includes("boolean")))
        type.append(element("small", "", "仅观察到用法"));
      const clues = p.evidence.filter(e => Object.hasOwn(abiEvidence, e)).map(e =>
        p.bits != null && ["mask", "signextend", "leftAligned"].includes(e) ?
          p.bits + " 位" + abiEvidence[e] : abiEvidence[e]);
      const evidence = element("td", "", clues.join("、") || "—");
      if (p.upperBound) {
        const n = BigInt(p.upperBound.exclusive);
        const limit = n < 65536n ? String(n) : (n & (n-1n)) === 0n ?
          "2^" + (n.toString(2).length-1) : "0x" + n.toString(16);
        const guard = element("small", "abi-bound", "头部字通过这处检查时");
        guard.append(readLink(p.upperBound, "< " + limit, "定位无符号范围检查"));
        evidence.append(guard);
      }
      if (p.uses?.length) {
        const uses = element("small", "abi-uses", "原值用于");
        for (const use of p.uses) {
          // A comparison can be the only witness for both roles.
          // Leave both in the metadata and show a single destination.
          if (!use.loopInput && use.role === "unsigned" && p.uses.some(u => u.role === "zero" &&
              u.start === use.start && u.end === use.end &&
              u.readingStart === use.readingStart && u.readingEnd === use.readingEnd)) continue;
          const orderTest = use.role === "zero" && ["<", ">", "<=", ">="].includes(use.visible);
          const label = use.comparisonOnly ? "变量间比较" : orderTest ? "无符号零值判断" : operandUses[use.role][0];
          if (use.loopInput) {
            uses.append(readLink(use.loopInput, "循环初值", "定位进入循环时的输入", true));
            uses.append(readLink(use, "首轮" + label, "首次进入循环时若执行到此处，操作数来自该参数。后续迭代可以换值。", true));
          } else {
            uses.append(readLink(use, label, "定位 " + use.visible + " 的参数用法"));
          }
        }
        evidence.append(uses);
      }
      const condition = elementCondition(p, layout.params);
      if (condition) evidence.append(condition);
      const attrs = [];
      if (p.base != null) attrs.push("起点 x" + p.base);
      const length = "长度" + (p.length == null ? "" : " x" + p.length);
      if (p.lengthRead) attrs.push(readLink(p.lengthRead, length, "定位长度读取"));
      else if (p.length != null) attrs.push(length);
      if (p.stride != null) attrs.push("步长 " + p.stride + " 字节");
      if (attrs.length) {
        const details = element("small");
        for (const attr of attrs) {
          if (details.hasChildNodes()) details.append(" · ");
          details.append(attr);
        }
        evidence.append(details);
      }
      row.append(key, type, evidence);
      rows.append(row);
      function showField(f, indexed) {
        const field = element("tr");
        const candidate = element("td");
        candidate.append(element("code", "", f.candidate));
        const base = p.base == null ? "起点" : "x" + p.base;
        let label = "↳ 字段", info = base + " + " + f.offset;
        if (indexed) {
          label = "↳ 元素 i";
          const at = base + " + 32 + i × " + p.stride + (f.offset ? " + " + f.offset : "");
          info = "字段 +" + f.offset + " · " + at;
        } else if (p.kind === "bytes") {
          label = "↳ 内容 +" + (f.offset - 32);
          info = "读取 32 字节 · " + info;
        } else if (p.kind === "array") {
          // The ABI base addresses the length word. The first
          // element starts immediately after it, at relative byte 32.
          const delta = f.offset - 32;
          label = "↳ 元素 " + Math.floor(delta / p.stride);
          info = "字段 +" + (delta % p.stride) + " · " + info;
        }
        if (f.local != null) info += " → x" + f.local;
        if (f.bits != null) info += " · " + f.bits + " 位";
        const name = element("th");
        name.scope = "row";
        if (f.start != null) {
          const offset = p.kind === "array" && !indexed ? (f.offset - 32) % p.stride : f.offset;
          const target = readLink(f, label, "定位字段读取");
          target.setAttribute("aria-label", (p.kind === "bytes" ? label : label + " 字段偏移 " + offset) + "，定位读取");
          name.append(target);
        } else name.textContent = label;
        field.append(name, candidate, element("td", "", info));
        rows.append(field);
      }
      for (const f of p.fields) showField(f, false);
      for (const f of p.elementFields || []) showField(f, true);
    }
    showSignatures();
  }

  jump.onclick = () => locate(layouts[selector.selectedIndex], jump);
  selector.onchange = () => { showParams(); locate(layouts[selector.selectedIndex], jump); };
  toggle.onclick = () => {
    termHelp.close();
    panel.hidden = !panel.hidden;
    toggle.setAttribute("aria-expanded", String(!panel.hidden));
    if (!panel.hidden) showSource(false);
    if (!panel.hidden && !requested) {
      requested = true;
      showParams();
      lookupSignatures();
    }
  };
  // Rebuild the highlight on a projection change without jumping back to
  // an old ABI target when the reader has since scrolled elsewhere.
  function remember() {
    if (!active) return;
    const {item, button, target} = active;
    const pane = code.getBoundingClientRect(), rect = target.getClientRects()[0];
    const visible = rect && rect.top < pane.bottom && rect.bottom > pane.top &&
      rect.left < pane.right && rect.right > pane.left;
    return () => locate(item, button, !!visible);
  }
  function follow() {
    if (sections?.selected && sections.selected !== selector.value) {
      selector.value = sections.selected;
      if (requested) showParams();
    }
  }
  follow();
  return {clear, remember, follow};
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

// Resolve just the invocation the reader points at. The verified byte
// spans distinguish a declaration from every use, including two calls
// with identical arguments. Only the first argument may carry a price.
function callAt(model, full, name, source, unit) {
  const def = model.functions?.[Number(name.slice(1))];
  if (!def || "f" + def.id !== name) return;
  const at = encoder.encode(source.slice(0, unit)).length;
  const field = full ? "start" : "readingStart";
  let left = 0, right = def.calls.length;
  while (left < right) {
    const mid = (left + right) >>> 1;
    if (def.calls[mid][field] < at) left = mid + 1;
    else right = mid;
  }
  const use = def.calls[left];
  if (use?.[field] !== at) return;
  const read = model.reading.slice(use.readingStart, use.readingEnd);
  const raw = full ? model.full.slice(use.start, use.end) : read;
  // functionsIn accepts only single-line arguments without embedded
  // commas. A price list can have commas, so split the reading form.
  const first = name.length + 1;
  if (!raw.endsWith(read.slice(first))) return;
  const args = read.slice(first, -1).split(", ");
  const params = def.header.slice("fn ".length + first, def.header.indexOf(")")).split(", ");
  if (args.length !== params.length) return;
  const roles = def.wordCopy ? ["", "源偏移", "目标偏移", "字节数"] : [];
  let offset;
  const ordered = def.ordered?.get(use);
  if (ordered?.checked) {
    if (def.failure) roles[1] = "前置条件";
    const failure = i => (ordered.messages ?
      "使用 " + ordered.messages[i] + " 构造回退数据" :
      "走 " + ordered.action + (i ? " 的第一个分支" : " 的 else 分支")) +
      (ordered.pcs ? "（REVERT · PC " + ordered.pcs[i] + "）" : "");
    offset = "先检查 " + ordered.test + "，失败时" + failure(0) + "。通过后再检查 " +
      ordered.second + "，失败时" + failure(1) + "。";
  } else if (def.indexedWhile) {
    const word = "x" + def.inputs, image = "x" + (def.inputs + 1);
    offset = "每轮先检查 while 条件。通过后使用上一轮更新的缓冲区，第一轮使用传入的字节。" +
      "完成本轮计算后，先更新索引 " + word + "，再写回缓冲区 " + image + "。退出时返回" +
      (def.imageOnly ? "缓冲区。" : "索引和缓冲区。");
  } else if (def.copyWindow) {
    roles[0] = "输入缓冲区";
    offset = "每轮按 32 字节向前复制，读取上轮写入后的内容。后续写入完成后，从缓冲区偏移 64 重新读取起点。" +
      "返回起点、长度和更新后的缓冲区。长度为 " + args[3] + " + " + args[2] + " − 起点，按 256 位回绕。";
  } else if (def.paddedRange) {
    roles[0] = "输入缓冲区";
    roles[1] = "字节长度";
    roles[2] = "起始偏移";
    offset = "用 " + args[2] + " 加 " + args[1] + " 算出末端。若长度不是 32 的倍数，保留末字中的有效字节，" +
      "将余下字节清零。再从更新后的缓冲区偏移 64 读取游标，返回游标、补齐后的末端减去游标、缓冲区。";
  } else if (def.composed) {
    const {callee, count, word, image} = def.composed;
    roles[0] = "输入缓冲区";
    offset = "先调用 f" + callee + "(" + args.slice(0, count).join(", ") + ")。将返回的数值绑定到 " +
      word + "，将更新后的缓冲区绑定到 " + image + "，再执行后面的语句。";
  } else if (def.parents?.has(use)) {
    const parent = def.parents.get(use);
    roles[0] = "输入缓冲区";
    offset = "这是 f" + parent.id + " 的第一条语句。每次调用 f" + parent.id +
      " 都会先执行这里的读取和写入，按本次调用的参数计费。";
  } else if (def.flagCondition) {
    const {index, value} = def.flagCondition;
    roles[index] = "分支条件";
    offset = "当 " + args[index] + " 为 " + value + " 时执行第一个分支，为 " + !value + " 时执行 else 分支。";
  } else if (def.cursor) {
    roles[0] = "起始偏移";
    const {sum, increments} = def.cursor;
    offset = "从 " + args[0] + " 开始，依次加上 " + increments.join("、") + " 字节。" +
      "结果等于 " + args[0] + " + " + sum + "（按 256 位回绕）。每一段的内存费用仍按原顺序计算。";
  } else if (def.boundRead) {
    roles[0] = "缓冲区";
    roles[1] = "长度字段的字节偏移";
    if (def.boundRead === "index") roles[2] = "索引";
    const result = def.indexResults?.get(use);
    const rule = result ? result.flag + " 表示长度非零，" + result.index + " 是长度减一。长度为零时减法按 256 位回绕，调用方先检查 " +
      result.flag + "。" : def.boundRead === "index" ? "检查索引 " + args[2] + " 是否小于读到的长度。" :
      "检查读到的长度是否非零。";
    offset = "从 " + args[0] + " 的字节偏移 " + args[1] + " 开始，按大端读取 32 字节，末尾不足时右侧补零。" + rule;
  } else if (def.wordPair) {
    roles[0] = "缓冲区";
    roles[1] = "第一次读取";
    roles[2] = "第二次读取";
    const span = s => s + " 到 " + (Number(s) + 31);
    const describe = s => s.startsWith("x") ? "从 " + s + " 读取" : "读字节 " + span(s);
    offset = "在 " + args[0] + " 中先" + describe(args[1]) + "，再" + describe(args[2]) +
      "。每次按大端读取 32 字节，末尾不足时右侧补零。两次读取分别计费。";
  } else if (def.wordLoad) {
    roles[0] = "缓冲区";
    roles[1] = "字节偏移";
    const origin = args[1].startsWith("x") ? "从字节偏移 " + args[1] + " 开始" :
      "从字节偏移 " + args[1] + " 到 " + (Number(args[1]) + 31);
    offset = "在 " + args[0] + " 中" + origin + "，按大端读取 32 字节。末尾不足时右侧补零。";
  } else if (def.wordAddress) {
    const {base, index} = def.wordAddress;
    roles[0] = "缓冲区";
    roles[base] = "基址";
    roles[index] = "索引";
    offset = "在 " + args[0] + " 中从 " + args[base] + " + 32 + 32 × " + args[index] +
      " 处按大端读取 32 字节。偏移按 256 位无符号整数计算，末尾不足时右侧补零。";
  }
  if (def.directCopy) {
    const charge = "读写完成后，三个寄存器的更新和回跳费用一起列在 x4 的更新前。";
    offset = (offset ?? "每轮从最新缓冲区读取 32 字节，写回后两个游标各前进 32，剩余字节数减少 32。") + charge;
  }
  const from = def.images?.get(use);
  if (from !== undefined) {
    roles[0] = "输入缓冲区";
    offset = args[0] + " 是上一条 f" + from + " 调用返回的缓冲区。" + (offset ?? "");
  }
  return {raw, first:first + raw.length - read.length, paid:raw !== read, offset,
    bindings:params.map((param, i) => param + " ← " + args[i] + (roles[i] ? " · " + roles[i] : "")).join("\n")};
}

function mountArtifact(model, wire, elapsed, expected, termHelp, signal, position) {
  const {a, sites, hir, byPC, pcIndex, occurrences} = model;
  const formal = a.formal;
  const certified = formal.status === "certified";
  const formalPane = $("formal-code");
  const parentRows = $("physical-rows");
  let currentPage = 0, active = null;
  let marked = new Map();
  let selection = new Set();
  const selectedNodes = new Set();
  const nodeElements = new Map();
  const totalPages = Math.max(1, Math.ceil(sites.length / perPage));
  const status = $("formal-status");
  status.dataset.accepted = String(certified);
  if (certified) status.replaceChildren(element("span", "status-description", "生成器报告"), "已认证");
  else status.textContent = formal.guard ? "仅入口前缀已验证 · 未生成正式文本" : "仅有 HIR · 未生成正式文本";
  const mapping = $("mapping-status");
  if (a.mapping.length)
    mapping.replaceChildren(element("span", "mapping-description", "可重放的静态映射，"), "尚未独立复核");
  else mapping.textContent = "来源映射不可用";
  $("artifact-time").textContent = "产物生成 " + elapsed.toLocaleString() + " 毫秒";
  const blocked = formal.certificate?.excludedAccesses?.length || 0;
  $("artifact-profile").textContent = a.versions.fork + " · " +
    hir.length.toLocaleString() + " 字节 · " + sites.length.toLocaleString() + " 条物理指令";
  if (blocked) {
    status.append(" · " + blocked + " 个内存区间超出 gas 上限");
  }
  $("artifact-input").textContent = expected.address ?
    expected.address + " @ " + expected.blockHash :
    expected.example ? "内置示例 · " + expected.example : "直接输入的运行时代码";
  $("artifact-hash").textContent = a.sourceKeccak256;
  $("artifact-bytes").textContent = a.source;
  $("artifact-versions").textContent = JSON.stringify(a.versions, null, 2);
  const fileBase = "evm-" + a.sourceKeccak256.slice(2, 14) + "-" + expected.profile;
  $("download-json").onclick = () => saveFile(fileBase + ".json", "application/json", wire);
  $("download-text").disabled = !certified;
  $("download-text").onclick = certified ?
    () => saveFile(fileBase + ".evm", "text/plain;charset=utf-8", formal.text) : null;
  let expanded = false;
  const sections = mountSections(model, formalPane, {
    entry: expected.address ? undefined : entryLink(model),
    previewCall(e, name, openCall) {
      // A touch has no hover step. Preserve the exact validated call so
      // the user can trace its operands before visiting the definition.
      const hit = termHelp.atPoint(e.clientX, e.clientY);
      if (hit?.range.toString() !== name) return false;
      termHelp.show({...hit, openCall});
      return true;
    },
    change() {
      termHelp.close();
      layouts?.clear();
      renderFormal(expanded);
      layouts?.follow();
      select(selection, false);
    },
    range(view, from, to) { return layoutRange(view, formalPane, nodeElements, from, to); },
    reveal(target) {
      termHelp.close();
      layouts?.clear();
      revealText(formalPane, target.getClientRects()[0], true);
    }
  }, signal, position?.section);
  const layouts = mountLayouts(model, nodeElements, () => expanded, termHelp, signal, sections);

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
        .replaceAll("EvmSemantics.Operation.", "").replace(/^Action\./, "");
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
    scroller.scrollTop = Math.max(0, row.offsetTop - Math.max(30, scroller.clientHeight / 3));
  }

  function select(ids, revealHidden = true) {
    if (revealHidden) layouts?.clear();
    selection = ids;
    // A hidden resource on its own must be revealed for reverse navigation.
    // When the instruction also contributes data, keep the reading visible
    // until the user chooses the resource link or filter explicitly.
    if (revealHidden && !expanded && ids.size && [...ids].every(id => occurrences.get(id).role === "resource"))
      renderFormal(true);
    if (revealHidden && ids.size && ![...ids].some(id => nodeElements.has(id))) {
      const first = [...ids].map(id => occurrences.get(id)).find(loc => expanded || loc.role !== "resource");
      if (first) sections?.reveal(first);
    }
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
    if (first && revealHidden) revealText(formalPane, first.getClientRects()[0], !active.loc);
  }

  function currentEdges() {
    if (!active) return [];
    if (active.loc) {
      const view = expanded || active.loc.role === "resource" ? model.full : model.reading;
      // A click on a shared expression asks for every use. A cost link
      // already identifies the exact jump in the caller's certificate.
      const sites = active.fromChoice ? [active.loc] : view.sharedSites.get(active.loc.id) ?? [active.loc];
      return sites.flatMap(loc => loc.origins.map(o => ({loc, o})));
    }
    // inspectArtifact checked every hirIndex against its instruction PC.
    const edges = byPC.get(active.site.pc);
    return (edges ?? []).filter(({o}) => active.mode !== "byte" ||
      (active.offset >= o.start && active.offset < o.end));
  }

  function showSelection() {
    showSource(true);
    document.querySelector(".trace-detail").scrollTop = 0;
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
        const label = roles[loc.role] + " · " + id + " · 正式文件 " + range(loc.start, loc.end);
        reverseLinks.append(button(label, "link-chip back-link", () => forward(loc)));
      }
    }
    const shown = new Set();
    if (model.logWindows) for (const id of ids) {
      const info = model.logWindows.get(id);
      if (!info || shown.has(info.fee.id)) continue;
      shown.add(info.fee.id);
      const fee = active.loc?.id !== info.fee.id;
      const label = "LOG" + info.topics + " · 原内存 " + range(info.lo, info.hi) + " · " +
        (fee ? "查看 PC " + info.storePC + " 的写入费用" : "查看 PC " + info.pc + " 的日志");
      reverseLinks.append(button(label, "link-chip log-link", () => forward(fee ? info.fee : info.event)));
    }
    if (model.guards) {
      const pairs = new Set([...ids].map(id => model.guards.links.get(id)).filter(Boolean));
      for (const pair of pairs) for (const {label, visit} of guardTargets(pair))
        reverseLinks.append(button(label, "link-chip guard-link", visit));
    }
    const choices = new Set();
    let selectedFee;
    for (const id of ids) {
      const link = model.choiceLinks.get(id);
      if (!link || choices.has(link.test.id)) continue;
      choices.add(link.test.id);
      selectedFee = link;
      const label = link.bit + (link.yes ? " 为真时" : " 为假时") + "扣 " + link.cost + " gas · 查看判断";
      reverseLinks.append(button(label, "link-chip choice-link", () => forward(link.test, true)));
    }
    if (choices.size === 1) {
      const preview = choicePreview(model, selectedFee);
      if (preview) reverseLinks.append(preview);
    }
    const subject = active.loc ? roles[active.loc.role] + " " + active.loc.id :
      (active.mode === "byte" ? "字节 " + active.offset + " · " :
        active.mode === "hir" ? "HIR[" + active.site.pc + "] · " : "") + "PC " + active.site.pc;
    $("selection-info").textContent = subject + "　" + (edges.length ?
      marked.size + " 条指令 · " + ids.size + " 个高级节点" :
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

  function forward(loc, fromChoice = false) {
    if (fromChoice) sections?.reveal(loc, true);
    active = {loc, fromChoice};
    $("origin-filter").value = "all";
    showSelection();
  }

  function reverse(site, mode, offset) {
    active = {site, mode, offset};
    $("origin-filter").value = "all";
    showSelection();
  }

  function occurrence(loc) {
    const item = element("span", "occurrence role-" + loc.role);
    item.dataset.occurrence = loc.id;
    item.setAttribute("role", "button");
    item.tabIndex = 0;
    item.setAttribute("aria-description", roles[loc.role] + " · " + loc.id);
    nodeElements.set(loc.id, item);
    return item;
  }

  // Keep the innermost source occurrence as the click/Enter target. A text
  // selection must survive the click fired at the end of a drag.
  formalPane.onclick = e => {
    const selected = window.getSelection();
    if (!selected.isCollapsed && selected.containsNode(formalPane, true)) return;
    const touch = e.pointerType === "touch" && termHelp.atPoint(e.clientX, e.clientY);
    const item = e.target.closest(".occurrence");
    if (item) forward(occurrences.get(item.dataset.occurrence));
    // Source navigation can scroll the pane. Position the card afterwards.
    if (touch) termHelp.show(touch);
  };
  formalPane.onkeydown = e => {
    if (e.key !== "Enter" && e.key !== " ") return;
    const item = e.target.closest(".occurrence");
    if (!item) return;
    e.preventDefault();
    termHelp.close();
    forward(occurrences.get(item.dataset.occurrence));
  };

  function appendGuard(diagnostic, {limit, short, long, selectors}) {
    const target = (test, pc) => button(test + " · PC " + pc, "link-chip",
      () => reverse(sites[pcIndex.get(pc)], "pc"));
    // Navigation highlights a physical instruction without manufacturing a
    // certified high-level occurrence for either incomplete continuation.
    const arms = element("span");
    arms.style.cssText = "display:flex; flex-wrap:wrap; gap:5px; margin-bottom:10px";
    arms.append(target("calldata 长度 < " + limit, short), target("calldata 长度 ≥ " + limit, long));
    diagnostic.append(arms);
    if (!selectors?.length) return;
    const list = element("span", "selector-links");
    list.setAttribute("role", "group");
    list.setAttribute("aria-label", "选择器比较与跳转目标");
    list.style.cssText = "display:grid; grid-template-columns:1.4fr 1fr; gap:5px; margin-top:5px; max-height:15rem; overflow:auto";
    for (const {pc, selector, target: dest} of selectors) {
      list.append(target(selector, pc), target("目标", dest));
    }
    diagnostic.append("选择器与目标（" + selectors.length + " 条）· 函数体尚未验证", list);
  }

  function guardTargets(pair) {
    return pair.exits.map((loc, i) => ({
      label:(i ? "右侧" : "左侧") + "失败 · PC " + pair.pcs[i],
      visit:() => forward(loc, true)
    }));
  }

  function guardAt(full, source, unit) {
    const at = encoder.encode(source.slice(0, unit)).length;
    const pair = model.guards[full ? "full" : "reading"].get(at);
    if (!pair) return;
    const pass = pair.pass ? "真" : "假", fail = pair.pass ? "假" : "真";
    return {
      summary:"左侧为" + fail + "时直接进入失败分支，跳过右侧的判断和费用。",
      rule:"只有左侧为" + pass + "才检查右侧并支付右侧的 @gas。两个条件共享 " + pair.terminal +
        "，每次最多走一条失败路径。" + (pair.paid ? "按所选路径的顺序计费。" : "") +
        "若 gas 不足，可能先触发 OutOfGas。",
      example:"左侧 " + pair.left + "\n右侧 " + pair.right,
      targets:guardTargets(pair)
    };
  }

  function renderFormal(full = false) {
    termHelp.setVersion(certified ? a.versions.language : null, (name, source, unit) =>
      callAt(model, full, name, source, unit),
      model.guards && ((source, unit) => guardAt(full, source, unit)));
    expanded = full;
    formalPane.replaceChildren();
    nodeElements.clear();
    selectedNodes.clear();
    const diagnostic = $("formal-error");
    diagnostic.replaceChildren();
    diagnostic.hidden = certified;
    formalPane.hidden = !certified;
    $("toggle-gas").hidden = !certified;
    $("toggle-wrap").hidden = !certified;
    $("toggle-fullscreen").hidden = !certified;
    if (!certified) {
      diagnostic.textContent = (formal.pc === null ? "" : "PC " + formal.pc + " · ") +
        (Object.hasOwn(reasonText, formal.reason) ? reasonText[formal.reason] : formal.reason) +
        "。可在来源对照中检查 HIR、反汇编与原始字节。";
      if (formal.guard) appendGuard(diagnostic, formal.guard);
      return;
    }
    const {root, slice} = sections?.render(full) || (full ? model.full : model.reading);
    const fragment = document.createDocumentFragment();
    const frames = [{parent: fragment, span: root, index: 0, previous: root.lo}];
    while (frames.length) {
      const frame = frames.at(-1);
      const child = frame.span.children[frame.index++];
      if (child) {
        const item = occurrence(child.loc);
        if (child.shared) {
          for (const loc of child.shared) nodeElements.set(loc.id, item);
          item.setAttribute("aria-description", "共用表达式，关联 " + child.shared.length + " 个指令位置");
        }
        frame.parent.append(slice(frame.previous, child.lo), item);
        frame.previous = child.hi;
        frames.push({parent: item, span: child, index: 0, previous: child.lo});
      } else {
        frame.parent.append(slice(frame.previous, frame.span.hi));
        frames.pop();
      }
    }
    formalPane.append(fragment);
    const whole = !sections || sections.current.id === "all";
    requireField(formalPane.textContent === (whole ? (full ? formal.text : formal.reading) : slice(root.lo, root.hi)),
      "高级语言位置与文本不一致。");
    if (!whole && root.lo) {
      const base = full ? model.full : model.reading;
      termHelp.setExcerpt({
        source: full ? formal.text : formal.reading,
        interval: () => ({start:base.slice(0, root.lo).length, raw:base.slice(root.lo, root.hi)}),
        expand: () => sections.expand()
      });
    }
    sections?.paint();
    formalPane.setAttribute("aria-label", whole ? (full ? "完整正式文本" : "高级语言正文") :
      sections.current.label + (full ? " · 含资源标注的节选" : " · 阅读节选"));
    $("toggle-gas").setAttribute("aria-pressed", String(full));
    $("toggle-gas").textContent = full ? "折叠资源" : "展开资源";
  }

  $("origin-filter").onchange = () => { if (active) showSelection(); };
  $("origin-filter").disabled = !a.mapping.length;
  $("toggle-gas").onclick = () => {
    const anchor = projectionAnchor(formalPane, selectedNodes.values().next().value);
    const restoreLayout = layouts?.remember();
    renderFormal(!expanded);
    // Keep selected resource ids across a manual fold. The same items are
    // highlighted again on expansion without replaying a navigation event.
    select(selection, false);
    if (anchor) restoreAnchor(formalPane, nodeElements.get(anchor.id), anchor);
    restoreLayout?.();
  };
  $("prev-page").onclick = () => { if (currentPage > 0) { currentPage--; renderPhysical(); } };
  $("next-page").onclick = () => { if (currentPage + 1 < totalPages) { currentPage++; renderPhysical(); } };
  $("evidence").open = false;
  $("origin-filter").value = "all";
  $("origin-links").replaceChildren();
  $("occurrence-links").replaceChildren();
  $("evidence-data").textContent = "";
  $("selection-info").textContent = "点击高级语句、数值、HIR、反汇编或任意字节查看对应来源。";
  renderFormal(!!position?.full);
  showSource(!certified);
  formalPane.scrollTo(position?.left ?? 0, position?.top ?? 0);
  document.querySelector(".physical-scroll").scrollTo(0, 0);
  if (!certified && pcIndex.has(formal.pc)) reverse(sites[pcIndex.get(formal.pc)], "pc");
  else renderPhysical();
  return sections;
}

// A meter can move a line by thousands of pixels in wrapped mode. Anchor
// the viewport to the nearest surviving occurrence, even after scrolling
// away from an old selection. Never derive a source PC from a screen offset.
function projectionAnchor(code, selected) {
  const pane = code.getBoundingClientRect();
  // A role near the far end of a long @frame collapses to a short payload.
  // Prefer the exact selected occurrence while it is still on screen.
  const hit = selected?.getClientRects()[0];
  if (hit && !selected.classList.contains("role-resource") && hit.bottom > pane.top &&
      hit.top < pane.bottom && hit.right > pane.left && hit.left < pane.right)
    return {id: selected.dataset.occurrence, selected: true, top: hit.top - pane.top, left: hit.left - pane.left};
  if (!code.scrollTop && !code.scrollLeft) return;
  const caret = document.caretPositionFromPoint?.(pane.left + 13, pane.top + 13);
  const node = caret?.offsetNode;
  if (!node || !code.contains(node)) return;
  let anchor = node.parentElement.closest(".occurrence:not(.role-resource)");
  if (!anchor) {
    const walker = document.createTreeWalker(code, NodeFilter.SHOW_ELEMENT);
    walker.currentNode = node;
    do { anchor = walker.nextNode(); } while (anchor?.classList.contains("role-resource"));
  }
  const rect = anchor?.getClientRects()[0];
  if (rect) return {id: anchor.dataset.occurrence, top: rect.top - pane.top, left: rect.left - pane.left};
}

function restoreAnchor(code, anchor, position) {
  const rect = anchor?.getClientRects()[0];
  if (!rect) return;
  const pane = code.getBoundingClientRect();
  code.scrollTop += rect.top - pane.top - position.top;
  if (code.scrollLeft) code.scrollLeft += rect.left - pane.left - position.left;
  if (position.selected) revealText(code, anchor.getClientRects()[0]);
}

export function createExplorer(listing, showReader, suspendReader) {
  let controller = null;
  let sourceMode = false;
  const rawInput = $("raw-source");
  const context = $("artifact-context");
  const panel = $("formal-panel");
  const placeholder = document.createElement("div");
  const code = $("formal-code");
  const termHelp = createTermHelp(code);
  const dialog = $("formal-fullscreen");
  const fullscreen = $("toggle-fullscreen");
  const wrap = $("toggle-wrap"), source = $("toggle-source"), drawer = $("source-panel");

  // Keep the same text under the top edge on either side of a reflow.
  function reflow(change) {
    termHelp.close();
    const {left, top} = code.getBoundingClientRect();
    const caret = document.caretPositionFromPoint?.(left + 13, top + 13);
    const rect = caret && code.contains(caret.offsetNode) ? caret.getClientRect?.() : null;
    const x = code.scrollLeft, y = code.scrollTop;
    const progress = code.scrollTop / Math.max(1, code.scrollHeight - code.clientHeight);
    change();
    const next = rect && caret.getClientRect?.();
    const pane = code.getBoundingClientRect();
    // A taller fullscreen pane clamps the last screen to a smaller scrollTop.
    // Reopening the shorter pane must keep the last line in view.
    code.scrollTop = progress >= 1 ? code.scrollHeight : y && next ?
      code.scrollTop + next.top - pane.top - (rect.top - top) :
      progress * (code.scrollHeight - code.clientHeight);
    code.scrollLeft = next ? code.scrollLeft + next.left - pane.left - (rect.left - left) : x;
  }

  function setFullscreen(open) {
    if (open) {
      placeholder.style.height = panel.offsetHeight + "px";
      panel.replaceWith(placeholder);
      dialog.append(panel);
      dialog.showModal();
    } else {
      dialog.close();
      placeholder.replaceWith(panel);
    }
    const label = open ? "退出全屏" : "全屏阅读";
    fullscreen.querySelector("span").textContent = label;
    fullscreen.title = label;
    fullscreen.setAttribute("aria-label", label);
    (open ? code : fullscreen).focus({preventScroll: true});
  }

  let unwrapped;
  wrap.onclick = () => {
    const wrapNow = !code.classList.contains("wrapped");
    const before = {top: code.scrollTop, left: code.scrollLeft, first: code.firstChild};
    reflow(() => {
      code.classList.toggle("wrapped", wrapNow);
      wrap.setAttribute("aria-pressed", String(wrapNow));
    });
    if (wrapNow) unwrapped = {...before, wrappedTop: code.scrollTop};
    else if (unwrapped?.first === before.first && unwrapped.wrappedTop === before.top)
      code.scrollTo(unwrapped.left, unwrapped.top);
    if (!wrapNow) unwrapped = null;
  };
  fullscreen.onclick = () => reflow(() => setFullscreen(!dialog.open));
  dialog.oncancel = event => {
    event.preventDefault();
    reflow(() => setFullscreen(false));
  };
  function toggleSource(focus) {
    termHelp.close();
    const open = drawer.hidden;
    showSource(open);
    if (focus) (open ? $("close-source") : source).focus({preventScroll: true});
  }
  source.onclick = event => toggleSource(event.detail === 0);
  $("close-source").onclick = () => toggleSource(true);
  document.addEventListener("keydown", event => {
    if (event.defaultPrevented || $("artifact-result").hidden ||
        (!panel.contains(event.target) && event.target !== document.body && event.target !== $("artifact-title"))) return;
    if (event.key === "Escape" && !drawer.hidden) {
      event.preventDefault();
      toggleSource(true);
    } else if (event.altKey && !event.ctrlKey && !event.metaKey) {
      if (event.code === "KeyJ") {
        event.preventDefault();
        toggleSource(true);
      } else if (event.code === "KeyZ" && !wrap.hidden) {
        event.preventDefault();
        wrap.click();
      }
    }
  });
  $("edit-input").onclick = () => {
    rawInput.focus({preventScroll: true});
    $("raw-lookup").scrollIntoView({block: "nearest"});
  };

  function reset() {
    unwrapped = null;
    showSource(false);
    resetLayouts();
    termHelp.setVersion(null);
    code.onclick = code.onkeydown = null;
    if (dialog.open) setFullscreen(false);
    controller?.abort();
    controller = null;
    $("artifact-result").hidden = true;
    $("artifact").hidden = true;
    $("artifact").setAttribute("aria-busy", "false");
    $("reading").hidden = sourceMode;
    $("artifact-progress").textContent = "";
    $("entry-notice").hidden = true;
    document.querySelector(".artifact-version").open = false;
    $("raw-error").hidden = true;
    for (const id of ["download-json", "download-text",
      "toggle-gas", "next-page", "prev-page"])
      $(id).onclick = null;
    $("origin-filter").onchange = null;
    context.onchange = null;
    for (const id of ["physical-rows", "formal-code", "formal-error", "origin-links", "occurrence-links", "evidence-data"])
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
    if (!url.searchParams.has("source") && !url.searchParams.has("example") && !url.searchParams.has("entry")) return;
    url.searchParams.delete("example");
    url.searchParams.delete("source");
    url.searchParams.delete("entry");
    history.replaceState(history.state, "", url);
  }

  async function request(input, url, opts, profile, position = null) {
    reset();
    const expected = {...input, profile};
    context.value = profile;
    const api = profile === "unrestricted" ?
      url + (url.includes("?") ? "&" : "?") + "context=unrestricted" : url;
    const current = new AbortController();
    controller = current;
    $("reading").hidden = true;
    $("artifact").hidden = false;
    $("back-to-reading").hidden = sourceMode;
    $("edit-input").hidden = !sourceMode;
    $("artifact-progress").textContent = "正在生成正式产物…";
    $("artifact").setAttribute("aria-busy", "true");
    try {
      const response = await fetch(api, {...opts, signal: current.signal});
      const envelope = await readEnvelope(response);
      if (controller !== current) return;
      const model = inspectArtifact(envelope.artifact, expected);
      $("artifact-result").hidden = false;
      const sections = mountArtifact(model, envelope.wire, envelope.analysisMs, expected, termHelp, current.signal, position);
      context.onchange = () => {
        const next = context.value;
        const link = new URL(location.href);
        // Only explicit sample links carry runtime data in history. Raw
        // paste stays in the POST body, and an address keeps its block hash.
        if (sourceMode && (link.searchParams.has("source") || link.searchParams.has("example"))) {
          if (next === "evm64") link.searchParams.delete("context");
          else link.searchParams.set("context", next);
          history.pushState(null, "", link);
        }
        // Both policies use the same reading and one header line. Keep
        // the viewport but build new occurrence maps for the selected file.
        request(input, url, opts, next, {
          top: code.scrollTop, left: code.scrollLeft,
          section: sections?.restoreId,
          full: $("toggle-gas").getAttribute("aria-pressed") === "true"
        });
      };
      $("artifact-progress").textContent = "";
      $("artifact-title").focus({preventScroll: true});
      $("artifact").scrollIntoView({block: "start"});
    } catch (e) {
      if (controller !== current || current.signal.aborted) return;
      $("artifact-result").hidden = true;
      $("artifact-progress").textContent = e instanceof SyntaxError ?
        "服务响应格式错误，请检查请求或服务版本。" : e.message;
    } finally {
      if (controller === current) $("artifact").setAttribute("aria-busy", "false");
    }
  }

  function openRaw(raw, profile = context.value) {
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
    const params = new URLSearchParams(location.search);
    const pinned = raw === rawInput.defaultValue && !params.has("source") &&
      params.getAll("example").length === 1 && params.get("example") === rawInput.dataset.example;
    const example = pinned ? rawInput.dataset.title : undefined;
    request({runtime, example}, "/api/artifact", {method: "POST", body: runtime,
      headers: {"Content-Type": "text/plain; charset=utf-8"}}, profile);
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
  $("address").addEventListener("input", forgetRawLink);
  for (const item of document.querySelectorAll("[data-runtime]"))
    item.onclick = () => { forgetRawLink(); openRaw(item.dataset.runtime); };
  $("inspect-address").onclick = () => {
    const current = listing();
    if (!current) return;
    const query = new URLSearchParams({address: current.address, blockHash: current.blockHash});
    request({address: current.address, blockHash: current.blockHash, runtime: current.runtime,
      codeHash: current.listing.codeHash}, "/api/artifact?" + query, {}, current.listing.readingContext);
  };
  return {reset, openAddress, openRaw};
}
