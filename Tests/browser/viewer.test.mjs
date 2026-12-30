import test from "node:test";
import assert from "node:assert/strict";
import { execFile, spawn } from "node:child_process";
import { once } from "node:events";
import { readFile } from "node:fs/promises";
import { createServer } from "node:http";
import { createInterface } from "node:readline";
import { fileURLToPath } from "node:url";
import { chromium, request } from "playwright-core";

// The workbench and the CLI share the runner's CPU quota. On a
// throttled host scale wall-clock watchdogs only. Keep the original
// assertions, application clocks and response measurements unchanged.
const waitScale = Number(process.env.LEAN_EVM_BROWSER_WAIT_SCALE ?? 1);
assert.ok(Number.isSafeInteger(waitScale) && waitScale >= 1 && waitScale * 180000 <= 0x7fffffff,
  "LEAN_EVM_BROWSER_WAIT_SCALE must be a positive integer within the timer range");
const watchdog = ms => ms * waitScale;

async function readerPage(browser, options) {
  const page = await browser.newPage(options);
  if (waitScale !== 1) page.setDefaultTimeout(watchdog(30000));
  return page;
}

const root = fileURLToPath(new URL("../../", import.meta.url));
// Compare the web service with the exact CLI and fixtures in its pinned dependency.
const core = fileURLToPath(new URL("../../.lake/packages/lean_evm_decompiler/", import.meta.url));
const weth = "0xc02aaa39b223fe8d0a0e5c4f27ead9083c756cc2";
const router = "0x7a250d5630b4cf539739df2c5dacb4c659f2488d";
const indirect = "0x" + "11".repeat(20);
const joined = "0x" + "22".repeat(20);
const dynamicBytes = "0x" + "33".repeat(20);
const multilineInputs = "0x" + "44".repeat(20);
const dynamicCode = "36805f6080376080f3";
const joinedCode = "36600c5760606040526013565b5f5f356040525b60405100";
const header = "0x" + "b5".repeat(32);
const fixture = "Tests/Fixtures/weth9.hex";

function checkReadingWidth(text, view) {
  let blockComment = false;
  for (const [index, line] of text.split("\n").entries()) {
    // Literal data and comments are intentionally atomic. An unbroken string
    // or hex literal can also exceed the target width without being split.
    if (blockComment) {
      const end = line.indexOf("*/");
      blockComment = end < 0;
      if (blockComment || line.slice(end + 2).trim() === "") continue;
    } else if (line.trimStart().startsWith("/*")) {
      const end = line.indexOf("*/");
      blockComment = end < 0;
      if (blockComment || line.slice(end + 2).trim() === "") continue;
    }
    if (/^\s*(?:\/\/|data \[|metadata \[)/.test(line)) continue;
    const literals = line.match(/"(?:\\.|[^"\\])*"|0x[\da-f]+/gi) || [];
    if (literals.some(literal => [...literal].length > 160)) continue;
    assert.ok([...line].length <= 160,
      `${view} ordinary code exceeds 160 columns at line ${index + 1}: ${line}`);
  }
}

function checkSampleBindings(text, view) {
  // This is a necessary definition-presence check, not a scope or semantics
  // proof. In particular it catches old block interfaces referring to words
  // whose definitions were removed after byte-valued memory replacement.
  const code = text.replace(/"(?:\\.|[^"\\])*"|\/\*[\s\S]*?\*\/|\/\/[^\n]*/g, "");
  // A bytesN cast is syntax. A bytesN variable outside call position
  // still needs a producing source checkpoint.
  const names = value => value.replace(/\bbytes(?:[1-9]|[12]\d|3[0-2])(?=\s*\()/g, "")
    .match(/\b(?:(?:v|local|bytes|storageHead|length|wordCount|paddedLength|returndata|packed|field|frame|packet|buffer|array|head|move|output|written|resultBytes)\d+|region\d+_\d+_\d+)\b/g) || [];
  const frozen = name => /^(?:returndata\d+|region\d+_\d+_\d+)$/.test(name);
  const defined = new Set();
  for (const match of code.matchAll(/^\s*(\w+|\(\s*\w+(?:\s*,\s*\w+)*\s*\))\s*=(?!=)/gm)) {
    for (const name of names(match[1])) if (!frozen(name)) defined.add(name);
  }
  // A snapshot belongs to the same CALL tuple as its success flag. An
  // ordinary assignment or a source signature must not certify a missing
  // call. Names retain their source PC even when the tuple wraps lines.
  for (const match of code.matchAll(/^\s*\(\s*(v(\d+)|_)\s*,\s*(returndata(\d+))\s*\)\s*=\s*evm\.(?:call|delegatecall|staticcall|callcode)\(/gm)) {
    if (match[2]) assert.equal(match[2], match[4],
      `${view} binds a return-data snapshot to another CALL's success flag`);
    defined.add(match[3]);
  }
  // Region references have their own namespace. A backedge may read the
  // previous version of its own phi tuple; presence is necessary, while
  // the Lean availability/edge checks establish its actual lazy scope.
  for (const match of code.matchAll(/^\s*\(\s*region\d+_\d+_\d+(?:\s*,\s*region\d+_\d+_\d+)*\s*\)\s*=\s*phi_bytes\s*\{/gm)) {
    for (const name of names(match[0])) defined.add(name);
  }
  // Source/receive signatures can span lines and contain nested skip(...)
  // fields. A receive field can also have an initializer; only its left side
  // defines a name, so an undeclared RHS cannot certify itself accidentally.
  for (const match of code.matchAll(/\b(?:block|instruction|receive) @\d+\(/g)) {
    const start = match.index + match[0].length;
    let depth = 1, end = start;
    for (; end < code.length && depth; end++) {
      if (code[end] === "(") depth++;
      if (code[end] === ")") depth--;
    }
    assert.equal(depth, 0, `${view} has an unterminated source signature`);
    const signature = code.slice(start, end - 1);
    let fieldStart = 0, nesting = 0;
    for (let i = 0; i <= signature.length; i++) {
      if (i === signature.length || (signature[i] === "," && nesting === 0)) {
        const target = signature.slice(fieldStart, i).split("=", 1)[0];
        for (const name of names(target)) if (!frozen(name)) defined.add(name);
        fieldStart = i + 1;
      } else if (signature[i] === "(") nesting++;
      else if (signature[i] === ")") nesting--;
    }
  }
  assert.deepEqual([...new Set(names(code))].filter(name => !defined.has(name)), [],
    `${view} references a word, byte sample, snapshot, region, or local with no producing definition`);
}

function checkRouterInvalidPaths(listing) {
  const guard = /require\(v(\d+) >= 2, on_fail \{\s*revert Error\("UniswapV2Library: INVALID_PATH"\)\s*\}\)/g;
  const lengths = new Set([...listing.matchAll(guard)].map(match => match[1]));
  assert.ok(lengths.has("16230") && lengths.has("17934"), "both dynamic path-length guards must retain their exact error");
  assert.doesNotMatch(listing, /\bbytePart(?:16338|18042)_/);
}

function checkRouterReadBindings(routerOutput) {
  const recoveredErrors = new Set([12215, 12287, 12304, 12376]);
  const frames = new Map([[10098, 10175], [11865, 11913], [12024, 12070]]);
  const literals = new Map([[11785, ["0x13d", "0x1fa"]], [21289, ["0x13d"]], [10055, ["0x13d", "0x1fa"]],
    [11958, ["0x13d", "0x1fa"]], [15142, ["0x13d", "0x1fa"]], [15181, ["0x13d", "0x1fa"]], [15270, ["0x1a1", "0x25e"]]]);
  // Regression.corpus checks all 48 original PCs against the actual byte
  // claims and final projection. Four of these physical loads only feed two
  // fully reconstructed error buffers in both views. Check their absence and
  // the two replacement payloads on each actual listing.
  const retainedReads = [9284, 11785, 14863, 17622, 17665, 18490, 21289,
    10055, 10098, 11865, 11958, 12024, 12215, 12287, 12304, 12376, 15142, 15181, 15270];
  for (const pc of retainedReads) {
    if (recoveredErrors.has(pc)) {
      assert.doesNotMatch(routerOutput, new RegExp(`\\bv${pc}\\b`));
      continue;
    }
    const bindings = [...routerOutput.matchAll(new RegExp("^\\s*v" + pc + " = (.+)$", "gm"))].map(match => match[1]);
    const consumer = frames.get(pc);
    if (consumer) {
      assert.match(routerOutput, new RegExp("frame" + consumer + " = memory\\.(?:abiFrame|cursorFrame)\\("));
      assert.ok(bindings.every(rhs => rhs === "frame" + consumer + ".start" || rhs === "mem64"));
    } else {
      const accepted = ["mem64", ...(literals.get(pc) || []), ...(pc === 15181 ? ["packet15268.header"] : [])];
      assert.ok(bindings.length > 0 && bindings.every(rhs => accepted.includes(rhs)),
        `Router lost the verified physical read at ${pc}: ${bindings}`);
    }
  }
  const eliminatedReads = [5119, 6447, 10956, 12613, 3572, 3661, 5205, 6533,
    9905, 9994, 10199, 11037, 11085, 11216, 11290, 11336, 11357, 11637, 11726,
    12094, 12699, 19659, 19731, 19760, 19832, 20755, 20827, 20880, 20952];
  for (const pc of eliminatedReads) assert.doesNotMatch(routerOutput, new RegExp(`\\bv${pc}\\b`),
    `Router restored a constant or dead source-word temporary at ${pc}`);
  // The next live read after the formerly unconsumed 11937 still captures
  // mem64 before its memory-writing consumer.
  assert.doesNotMatch(routerOutput, /^\s*v11937 =/m);
  for (const match of routerOutput.matchAll(/^\s*v11958 = (mem64|0x13d|0x1fa)$/gm)) {
    const frame = /frame12070 = memory\.(?:abiFrame|cursorFrame)\(at=([^,]+), cursor_slot=0x40, fields=abi\.encodeWithSelector\(0x89afcb44,/.exec(routerOutput.slice(match.index));
    assert.ok(frame && [match[1], "v11958"].includes(frame[1]), "11958 did not supply the 12070 call frame");
  }
}

function checkRouterCallSnapshots(text) {
  const lines = text.split("\n");
  const calls = lines.flatMap((line, index) =>
    line.trim() === "(v20373, returndata20373) = evm.staticcall(" ? [index] : []);
  assert.ok(calls.length > 0, "Router lost STATICCALL 20373's result tuple");
  for (const start of calls) {
    const indent = lines[start].match(/^[ \t]*/)[0];
    const end = lines.findIndex((line, index) => index > start && line === indent + ")");
    assert.ok(end > start, "Router STATICCALL 20373 has no closing argument list");
    assert.equal(lines[start + 1].trim(), "gas=evm.gas(),",
      "the GAS sample must remain adjacent to its own CALL");
    const inputs = lines.slice(start + 1, end).map(line => line.trim());
    assert.ok(inputs.some(line => /^input_data=bytePart20373_\d+,?$/.test(line)) ||
      inputs.includes("input_data=abi.encodeWithSelector(0xe6a43905, decode32(bytes20278), decode32(bytes20286)),"),
      "Router STATICCALL 20373 lost its sampled selector or ordered input words");
    // Check every printed occurrence and its immediately following success
    // and length guards. A guard elsewhere, or on a different call's buffer,
    // cannot justify decoding these returned bytes.
    const next = lines.slice(end + 1, end + 6).map(line => line.trim());
    assert.equal(next[0], "v20374 = iszero(v20373)");
    assert.equal(next[1], "require(v20374 == 0, failure_data = returndata[0, length=evm.returndatasize()])");
    assert.equal(next[2], "require(uint256(length(returndata20373)) >= 0x20, failure_data = empty)");
    const decoded = /^(bytePart20414_\d+) = return_data_slice\(returndata20373, 0, 0x20\)$/.exec(next[3]);
    assert.ok(decoded, "Router reads a word from a different return-data snapshot");
    assert.equal(next[4], `v20414 = decode32(${decoded[1]})`);
  }
}

async function checkRegionHelp(page, text) {
  const tuple = /^\s*\(\s*region\d+_\d+_\d+(?:\s*,\s*region\d+_\d+_\d+)*\s*\)\s*=\s*phi_bytes\s*\{/m.exec(text);
  assert.ok(tuple, "Router must expose a live region phi definition");
  const reference = /region(\d+)_(\d+)_(\d+)/.exec(tuple[0]);
  const rowAt = offset => page.locator(`.line[data-n="${text.slice(0, offset).split("\n").length}"]`);
  const definition = rowAt(tuple.index + reference.index);
  await definition.scrollIntoViewIfNeeded();
  await definition.locator(".reg", {hasText: new RegExp(`^${reference[0]}$`)}).click();
  assert.match(await page.locator("#symbol-help").textContent(), new RegExp(
    `进入块 PC ${reference[1]}.*同时绑定.*上下文 ${reference[2]}，槽 ${reference[3]}.*上一轮.*不会重新读取内存`));
  const phiOffset = tuple.index + tuple[0].indexOf("phi_bytes");
  const phiRow = rowAt(phiOffset);
  await phiRow.locator(".prim", {hasText: /^phi_bytes$/}).click();
  assert.match(await page.locator("#symbol-help").textContent(), /实际到达的前驱.*旧版本.*全部 yield.*同时绑定.*未选择的分支不求值/);
  const nextLine = text.indexOf("\n", phiOffset) + 1;
  assert.ok(nextLine > 0 && /^\s*from @\d+: lazy \{/.test(text.slice(nextLine)),
    "a region phi must keep its predecessor-selected lazy RHS");
  const incoming = rowAt(nextLine);
  await phiRow.getByRole("button").click();
  assert.ok(await incoming.isHidden(), "folding a region tuple must hide its edge RHS");
  assert.ok(await phiRow.isVisible());
  await phiRow.getByRole("button").click();
  assert.ok(await incoming.isVisible());
}

async function checkCompactImageHelp(page, text) {
  for (const [name, explanation] of [
    ["overlay_image", /不可变 background.*从旧到新.*空片段.*不会重新读取/],
    ["patch_window", /before.*base.*at.*data.*自然数地址.*旧字节.*不读取或写入/],
    ["prefix", /至多.*实际返回较短时不补零.*旧尾部/]
  ]) {
    assert.match(text, new RegExp(`\\b${name}\\(`), `Router must exercise ${name}`);
    const row = page.locator(".line").filter({hasText: new RegExp(`\\b${name}\\(`)}).first();
    await row.scrollIntoViewIfNeeded();
    await row.locator(".prim", {hasText: new RegExp(`^${name}$`)}).first().click();
    assert.match(await page.locator("#symbol-help").textContent(), explanation);
  }
}

test("sample bindings require call snapshots and region phi definitions", () => {
  const listing = `
(v7, returndata7) = evm.staticcall(gas=1, target=2, input_data=empty)
require(uint256(length(returndata7)) >= 0x20, failure_data = empty)
(
    region42_3_1,
    region42_3_2
) = phi_bytes {
    from @9: lazy { yield (return_data_slice(returndata7, 0, 0x20), empty) }
    from @48: lazy { yield (region42_3_2, region42_3_1) }
}
v49 = decode32(region42_3_1)
`;
  checkSampleBindings(listing, "snapshot/region fixture");
  assert.throws(() => checkSampleBindings(listing.replace("length(returndata7)", "length(returndata8)"), "missing snapshot"),
    /no producing definition/);
  assert.throws(() => checkSampleBindings(listing.replace("(v7, returndata7)", "(v8, returndata7)"), "wrong call"),
    /another CALL's success flag/);
  assert.throws(() => checkSampleBindings("returndata7 = empty\nv8 = length(returndata7)", "forged snapshot"),
    /no producing definition/);
  assert.throws(() => checkSampleBindings("region42_3_1 = empty\nv8 = decode32(region42_3_1)", "forged region"),
    /no producing definition/);
  assert.throws(() => checkSampleBindings(listing.replace("yield (region42_3_2,", "yield (region42_9_2,"), "missing region"),
    /no producing definition/);
  assert.throws(() => checkSampleBindings("receive @12(local1 = v9)", "undefined receive input"),
    /no producing definition/);
});

function checkTransferCopies(text) {
  // The generic copy laws are proved in Lean. These assertions check that the
  // two actual browser/CLI occurrences record their post-substitution reads
  // and that removing tuple fields does not erase the used branch result.
  const lines = text.split("\n");
  for (const selector of ["23b872dd", "a9059cbb"]) {
    const start = lines.findIndex(line => line.trim() === `0x${selector} => {`);
    assert.ok(start >= 0, `missing transfer selector 0x${selector}`);
    const padding = lines[start].match(/^\s*/)[0];
    const end = lines.findIndex((line, index) => index > start && line === padding + "}");
    assert.ok(end > start, `unterminated transfer selector 0x${selector}`);
    const arm = lines.slice(start + 1, end).join("\n");
    // Local numbering changes when an earlier byte consumer loses a copy.
    // Check the actual demand: one shared branch result, two definitions,
    // and its subsequent conditional read. An assignment cannot justify its
    // own retention, and no other tuple component may survive under any name.
    const locals = arm.match(/\blocal\d+\b/g) || [];
    const targets = [...new Set(locals)];
    assert.equal(targets.length, 1, `transfer selector 0x${selector} retained an extra copy component`);
    const [target] = targets;
    const definitions = [...arm.matchAll(new RegExp(`^\\s*${target} = (.+)$`, "gm"))];
    assert.equal(definitions.length, 2, `transfer selector 0x${selector} lost a branch definition`);
    for (const definition of definitions) assert.doesNotMatch(definition[1], /\blocal\d+\b/,
      `transfer selector 0x${selector} kept a self-supporting copy`);
    assert.equal((arm.match(new RegExp(`\\bif ${target} != 0 \\{`, "g")) || []).length, 1,
      `transfer selector 0x${selector} lost the retained target's real conditional read`);
    assert.equal(locals.length, 3, `transfer selector 0x${selector} introduced another local use or assignment`);
  }
}

function checkBoundedStringGetters(text) {
  const lines = text.split("\n");
  for (const [selector, slot] of [["06fdde03", "0"], ["95d89b41", "1"]]) {
    const start = lines.findIndex(line => line.trim() === `0x${selector} => {`);
    assert.ok(start >= 0, `missing bounded getter 0x${selector}`);
    const padding = lines[start].match(/^\s*/)[0];
    const end = lines.findIndex((line, index) => index > start && line === padding + "}");
    assert.ok(end > start, `unterminated bounded getter 0x${selector}`);
    const bodyLines = lines.slice(start + 1, end);
    const body = bodyLines.join("\n");
    assert.ok(bodyLines.length <= 20,
      `bounded getter 0x${selector} expanded beyond its storage builder and common return`);
    assert.doesNotMatch(body, /overlay_slice\(|layout_checks\(|evm\.exp\(|decode32\(|\b(?:mem\d+|local\d+|paddedLength\d+|bytePart\d+(?:_\d+)?)\b/,
      `bounded getter 0x${selector} retained an unreachable fallback, tail mask or dead scratch alias`);
    const returned = /return_bytes\(abi_dynamic_frame\(offset_word=be32\(0x20\),\s*length_word=be32\((length\d+)\),\s*payload=pad_right_32\(pad_slice\((bytes\d+), 0, \1\)\)\)\)/.exec(body);
    assert.ok(returned, `bounded getter 0x${selector} did not return its single checked padded prefix`);
    const [, length, payload] = returned;
    assert.match(body, new RegExp(`^\\s*${length} = `, "m"));
    assert.match(body, new RegExp(`^\\s*storageHead\\d+ = evm\\.sload\\(${slot}\\)$`, "m"));
    assert.equal((body.match(/\breturn_bytes\(/g) || []).length, 1);
    assert.equal((body.match(/\bpad_right_32\(/g) || []).length, 1);
    assert.equal((body.match(/^\s*if /gm) || []).length, 2,
      `bounded getter 0x${selector} repeated its length choices after production`);
    assert.equal((body.match(/\bevm\.sload\(/g) || []).length, 2,
      `bounded getter 0x${selector} duplicated its storage head or per-word read`);
    assert.deepEqual([...new Set(body.match(/\bbytes\d+\b/g) || [])], [payload],
      `bounded getter 0x${selector} retained a redundant copied payload`);
    const initial = bodyLines.findIndex(line => line.trim() === `${payload} = empty`);
    const loop = bodyLines.findIndex(line => /^\s*for \(i\d+ = 0; /.test(line));
    assert.ok(initial >= 0 && initial < loop, `bounded getter 0x${selector} lacks its empty-path initializer`);
    const index = /for \((i\d+) = 0;/.exec(bodyLines[loop])[1];
    const append = bodyLines.findIndex(line => new RegExp(
      `^\\s*${payload} = ${payload} \\+\\+ be32\\(evm\\.sload\\(add256\\(\\w+, ${index}\\)\\)\\)$`).test(line));
    const closing = bodyLines.findIndex((line, position) => position > loop && line.trim() === "}");
    assert.ok(loop < append && append < closing,
      `bounded getter 0x${selector} did not produce its returned payload inside the loop`);
  }
}

async function checkByteLocalHelp(page, text) {
  for (const [role, description] of [
    ["storageHead", /PC \d+.*SLOAD.*存储头.*不会重新读取/],
    ["length", /PC \d+.*存储头.*字节长度/],
    ["wordCount", /32 字节片段数.*迭代数/],
    ["paddedLength", /PC \d+.*对齐到 32 字节.*256 位算术/],
    ["byteScalar", /共享的标量表达式/],
    ["bytePart", /字节片段.*对应路径/],
    ["byteIndex", /局部字节索引.*yield/],
    ["byteAddress", /自然数地址.*不会读取内存/],
    ["byteOffset", /自然数偏移.*捕获的字节值/],
    ["byteChoice", /字节查询的结果.*yield/],
    ["byteSource", /来源索引.*none/]
  ]) {
    // A more precise byte value can remove generator-only temporaries.
    // Inspect every role that the real output still defines; do not demand
    // dead byteIndex/byteChoice bindings just to exercise their tooltips.
    if (!new RegExp(`\\b${role}\\d+(?:_\\d+)?\\b`).test(text)) continue;
    // Rows exist before their offscreen tokens are highlighted. Scroll the
    // raw-text row first, then wait for its interactive register token.
    const row = page.locator(".line").filter({hasText: new RegExp(`\\b${role}\\d+(?:_\\d+)?\\b`)}).first();
    await row.scrollIntoViewIfNeeded();
    const symbol = row.locator(".reg").filter({hasText: new RegExp(`^${role}\\d+(?:_\\d+)?$`)}).first();
    await symbol.click();
    assert.match(await page.locator("#symbol-help").textContent(), description,
      `${role} is missing its byte-value explanation`);
  }
}

async function checkOverlayFolding(page, text, shared = true) {
  const lines = text.split("\n");
  const start = lines.findIndex(line => /^\s*\w+ = overlay_slice\($/.test(line));
  assert.ok(start >= 0, "the unresolved alias path must retain its finite exact overlay");
  const indent = lines[start].length - lines[start].trimStart().length;
  const end = lines.findIndex((line, index) => index > start && line.trim() === ")" &&
    line.length - line.trimStart().length === indent);
  assert.ok(end > start + 1, "overlay is missing its matching ) at the original indentation");
  const writes = lines.findIndex((line, index) => index > start && index < end && /writes=\[$/.test(line));
  assert.ok(writes > start, "overlay must expose the ordered placement list");
  const writesIndent = lines[writes].length - lines[writes].trimStart().length;
  const listClosings = lines.flatMap((line, index) => index > writes && index < end &&
    /^\]/.test(line.trim()) && line.length - line.trimStart().length === writesIndent ? [index] : []);
  const writesEnd = listClosings.at(-1);
  assert.ok(writesEnd > writes, "overlay placement expression is missing its closing list");
  assert.match(lines[writesEnd].trim(), shared ? /^\] : \[\]\)$/ : /^\]$/,
    "overlay placement expression has an incomplete final delimiter");
  const tailStart = shared ? listClosings[0] : -1;
  if (shared) {
    assert.ok(tailStart < writesEnd, "the shared overlay must retain its conditional tail");
    assert.match(lines[tailStart].trim(), /^\] \+\+ \(.+ \? \[$/,
      "the common placement list must continue into a lazy conditional tail");
  }
  const placement = lines.findIndex((line, index) => index > writes && index < writesEnd && /word_starts_wrap\(/.test(line));
  assert.ok(placement > writes, "overlay must retain explicit word-start wrapping in the alias path");
  const tailPlacement = shared ? lines.findIndex((line, index) => index > tailStart && index < writesEnd && /linear\(/.test(line)) : -1;
  if (shared) assert.ok(tailPlacement > tailStart, "the lazy tail must retain its actual placement");
  const row = index => page.locator(`.line[data-n="${index + 1}"]`);
  const heading = row(start);
  const closing = row(end);
  const following = row(end + 1);
  await heading.scrollIntoViewIfNeeded();
  assert.ok(await row(placement).isVisible());
  assert.ok(await closing.isVisible());
  assert.ok(await following.isVisible());
  // The placement expression owns both lists in prefix ++ (condition ? tail
  // : []). Folding it must consume their delimiters and tail body, while the
  // enclosing query's ) and the following statement remain visible.
  await row(writes).getByRole("button").click();
  assert.ok(await row(placement).isHidden());
  for (const index of listClosings) {
    assert.ok(await row(index).isHidden(), "folded placements left a closing ] visible");
  }
  if (shared) assert.ok(await row(tailPlacement).isHidden(), "folded placements left the conditional tail body visible");
  assert.ok(await closing.isVisible());
  assert.ok(await following.isVisible());
  await row(writes).getByRole("button").click();
  if (shared) {
    // The tail also folds independently, including its ] : []) closer, and
    // leaves the common word placements available for inspection.
    await row(tailStart).getByRole("button").click();
    assert.ok(await row(placement).isVisible());
    assert.ok(await row(tailPlacement).isHidden());
    assert.ok(await row(writesEnd).isHidden());
    assert.ok(await closing.isVisible());
    await row(tailStart).getByRole("button").click();
    assert.ok(await row(tailPlacement).isVisible());
    assert.ok(await row(writesEnd).isVisible());
  }
  await heading.getByRole("button").click();
  assert.equal(await heading.getByRole("button").getAttribute("aria-expanded"), "false");
  assert.ok(await row(placement).isHidden());
  assert.ok(await row(writesEnd).isHidden());
  assert.ok(await closing.isHidden(), "folded overlay left its closing ) visible");
  assert.ok(await following.isVisible(), "folding an overlay hid the following statement");
  await heading.getByRole("button").click();
  assert.ok(await row(placement).isVisible());
  assert.ok(await row(writesEnd).isVisible());
  assert.ok(await closing.isVisible());
  for (const [name, explanation] of [
    ["overlay_slice", /从旧到新.*最后覆盖.*不重新读取/],
    ["linear", /自然数地址.*不回绕/],
    ["word_starts_wrap", /起点按 2\^256 回绕.*尾字节绕回零/]
  ]) {
    const placementRow = page.locator(".line").filter({hasText: new RegExp(`\\b${name}\\(`)}).first();
    await placementRow.scrollIntoViewIfNeeded();
    const token = placementRow.locator(".prim", {hasText: new RegExp(`^${name}$`)}).first();
    await token.click();
    assert.match(await page.locator("#symbol-help").textContent(), explanation);
  }
}

async function checkFolding(page, fullText) {
  const rowWith = (text) => page.locator(".line").filter({hasText: text});
  const thenIndex = fullText.split("\n").findIndex(line => /^\s*if 0x1f < length\d+ \{$/.test(line));
  assert.ok(thenIndex >= 0, "the storage-length branch must retain its own foldable body");
  // The full row also includes the gutter's line number. Match the source
  // text first, then address the row so an anchored regex stays exact.
  const thenArm = page.locator(`.line[data-n="${thenIndex + 1}"]`).getByRole("button");
  const hash = rowWith("v1364 = keccak256(");
  assert.equal(await hash.count(), 1);
  assert.ok(await hash.isVisible());
  await thenArm.click();
  assert.ok(await hash.isHidden());
  assert.ok(await rowWith("} else {").first().getByRole("button").isVisible());
  await thenArm.press("Enter");

  const outer = rowWith("if evm.calldatasize() >= 4 {").getByRole("button");
  const dispatch = rowWith("match v53 {").getByRole("button");
  const arm = rowWith("0x06fdde03 => {");
  const lineNumber = await arm.getAttribute("data-n");
  await dispatch.press("Space");
  await outer.click();
  assert.ok(await page.locator(".line[hidden]").count() > 96);
  assert.ok(await rowWith("metadata [3081, 3124)").isVisible());

  await page.context().grantPermissions(["clipboard-read", "clipboard-write"]);
  await page.locator("#copy").click();
  await page.getByRole("button", {name: "已复制"}).waitFor();
  const copied = await page.evaluate(() => navigator.clipboard.readText());
  assert.equal(copied, fullText);

  await page.locator("#tab-sourceOrder").click();
  assert.equal(await dispatch.getAttribute("aria-expanded"), "true");
  await page.locator("#tab-structured").click();
  assert.equal(await outer.getAttribute("aria-expanded"), "false");
  await outer.press("Enter");
  assert.equal(await dispatch.getAttribute("aria-expanded"), "false");
  assert.ok(await arm.isHidden());
  await dispatch.click();
  assert.ok(await arm.isVisible());
  assert.equal(await arm.getAttribute("data-n"), lineNumber);
}

async function startWorkbench(t, lookupCode) {
  const rpc = createServer(async (req, res) => {
    let body = "";
    for await (const chunk of req) body += chunk;
    const {id, method, params} = JSON.parse(body);
    let result;
    switch (method) {
      case "eth_chainId": result = "0x1"; break;
      case "eth_getBlockByNumber": result = {number: "0x1234", hash: header}; break;
      case "eth_getCode":
        if (params[1]?.blockHash !== header || params[1]?.requireCanonical !== true) {
          res.writeHead(400).end(); return;
        }
        result = lookupCode(params[0]);
        break;
      default: res.writeHead(400).end(); return;
    }
    res.writeHead(200, {"Content-Type": "application/json"}).end(JSON.stringify({jsonrpc: "2.0", id, result}));
  });
  rpc.listen(0, "127.0.0.1");
  await once(rpc, "listening");
  t.after(() => new Promise((done) => rpc.close(done)));

  const server = spawn(root + ".lake/build/bin/decompile-web", ["127.0.0.1", "0"], {
    cwd: root, env: {...process.env, ETH_RPC_URL: "http://127.0.0.1:" + rpc.address().port},
    stdio: ["ignore", "pipe", "inherit"]
  });
  t.after(() => server.kill());
  const output = createInterface({input: server.stdout});
  const [ready] = await Promise.race([
    once(output, "line"),
    once(server, "exit").then(([code]) => { throw new Error("server exited: " + code); })
  ]);
  output.close();
  return /127\.0\.0\.1:(\d+)/.exec(ready)[1];
}

test("query a pinned address, fold highlighted code and recover from an empty address", {timeout: watchdog(60000)}, async (t) => {
  const started = performance.now();
  const stage = name => console.log(`browser +${Math.round(performance.now() - started)}ms: ${name}`);
  const code = (await readFile(core + fixture, "utf8")).trim();
  const routerCode = (await readFile(core + "Tests/Fixtures/router02.hex", "utf8")).trim();
  let codeReads = 0;
  const port = await startWorkbench(t, (account) => {
    codeReads++;
    return account === weth ? "0x" + code : account === router ? "0x" + routerCode :
          account === indirect ? "0x5f3556" + "5b".repeat(129) :
          account === joined ? "0x" + joinedCode :
          account === dynamicBytes ? "0x" + dynamicCode : "0x";
  });
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport: {width: 390, height: 844}});
  const errors = [];
  page.on("pageerror", error => errors.push(error.message));
  const readListing = async (view) => {
    await page.waitForFunction((id) => document.querySelector("#tab-" + id).getAttribute("aria-selected") === "true" &&
      document.querySelector("#editor").getAttribute("aria-busy") === "false" && !document.querySelector("#listing").hidden, view);
    return (await page.locator(".line code").allTextContents()).join("\n");
  };
  // Each immutable input/context/view gets its own real CLI process. Cache
  // its promise immediately so prefetching and comparison cannot launch the
  // same command twice. Only one expected CLI runs at a time, alongside the
  // browser/server; all work remains inside this test's original deadline.
  const expectedListings = new Map();
  const cliChildren = new Map();
  let cliQueue = Promise.resolve();
  let closingCLI = false;
  t.after(async () => {
    closingCLI = true;
    const children = [...cliChildren];
    for (const [child] of children) {
      if (child.exitCode === null && child.signalCode === null) child.kill();
    }
    await Promise.all(children.map(([, closed]) => closed));
    await cliQueue;
  });
  const prefetchCLI = (input, args, context) => {
    const key = JSON.stringify([input, args, context]);
    if (expectedListings.has(key)) return expectedListings.get(key);
    // Address tabs show analysis views. Use their explicit flags so the
    // command line's certified default never substitutes for a reading view.
    const cliArgs = [...(args.length ? args : ["--reading"]), "--reading-context", context, ...input];
    const label = `${input[0] === "--file" ? input[1] : "inline bytecode"} ${context} ${args.join(" ") || "structured"}`;
    const result = cliQueue.then(async () => {
      if (closingCLI || t.signal.aborted) {
        return {error: t.signal.reason || new Error("test finished before expected CLI started")};
      }
      stage(`${label} CLI starting`);
      let child, closed;
      // Resolve failures as data immediately: a prefetched process may fail
      // before its UI comparison is reached. The original comparison below
      // still throws that failure, without an early unhandled rejection.
      const completed = new Promise(resolve => {
        child = execFile(core + ".lake/build/bin/decompile", cliArgs,
          {cwd: core, encoding: "utf8", maxBuffer: 8 * 1024 * 1024, signal: t.signal},
          (error, stdout, stderr) => resolve({error, stdout, stderr}));
        // AbortError can reach the callback before the OS process closes.
        // Keep this independent of error events and release the next queue
        // slot only after the actual child and its output streams close.
        closed = new Promise(resolveClose => child.once("close", resolveClose));
        cliChildren.set(child, closed);
      });
      const outcome = await completed;
      await closed;
      cliChildren.delete(child);
      stage(`${label} CLI ${outcome.error ? "failed" : "finished"}`);
      return outcome;
    }).catch(error => ({error}));
    cliQueue = result.then(() => {});
    expectedListings.set(key, result);
    return result;
  };
  const prefetchListing = (args, context, selectedFixture = fixture) =>
    prefetchCLI(["--file", selectedFixture], args, context);
  const expectedText = async result => {
    const outcome = await result;
    if (outcome.error) throw outcome.error;
    return outcome.stdout;
  };
  const expectListing = async (view, args, selectedFixture = fixture) => {
    const actual = await readListing(view);
    const context = await page.locator("#reading-context").inputValue();
    const label = `${selectedFixture} ${context} ${view}`;
    stage(`${label} ready; awaiting complete CLI output`);
    // The Router listing exceeds Node's default one-megabyte stdout cap.
    // Preserve the complete CLI text so this comparison cannot pass on a
    // truncated listing or lose later producing assignments.
    const expected = await expectedText(prefetchListing(args, context, selectedFixture));
    assert.equal(actual + "\n", expected);
    assert.doesNotMatch(actual, /[\u001b-\u001f]/, `${view} leaked typed reading metadata`);
    stage(`${label} full CLI comparison passed`);
    return actual;
  };

  const waitForDecompile = (address, context) => page.waitForResponse(response => {
    const url = new URL(response.url());
    return url.pathname === "/api/decompile" && url.searchParams.get("address")?.toLowerCase() === address &&
      url.searchParams.get("context") === context;
  });
  // Unrestricted execution retains the exact overlays. Keep their original
  // folding and dependency assertions independent of the bounded projection.
  prefetchListing([], "unrestricted");
  const firstResult = waitForDecompile(weth, "unrestricted");
  stage("WETH unrestricted request");
  await page.goto("http://127.0.0.1:" + port + "/decompiler?address=" + weth + "&context=unrestricted");
  const metadata = await (await firstResult).json();
  stage("WETH unrestricted response");
  assert.equal(metadata.listing.readingContext, "unrestricted");
  assert.ok(Number.isInteger(metadata.analysisMs) && metadata.analysisMs >= 0);
  assert.equal(typeof metadata.cacheHit, "boolean");

  assert.equal(await page.locator("#reading-context").inputValue(), "unrestricted");
  const fullText = await expectListing("structured", []);
  const duration = metadata.analysisMs < 1000 ? metadata.analysisMs + " 毫秒" : (metadata.analysisMs / 1000).toFixed(2) + " 秒";
  assert.equal(await page.locator("#analysis-time").textContent(), "分析耗时 " + duration + (metadata.cacheHit ? "（缓存结果）" : ""));
  prefetchListing(["--source-order"], "unrestricted");
  checkReadingWidth(fullText, "WETH structured");
  checkSampleBindings(fullText, "WETH structured");
  checkTransferCopies(fullText);
  assert.doesNotMatch(fullText, /\b(?:mload|mstore|mstore8|mcopy)\(|memory\[|cell\[|word_at\(/);
  assert.equal(await page.locator("#block-hash").textContent(), header);
  const colors = await page.evaluate(() => ["kw","prim","reg","num"].map(k => getComputedStyle(document.querySelector("." + k)).color));
  assert.equal(new Set(colors).size, 4);
  assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
  assert.equal(await page.locator("#analysis-status").textContent(), "反编译已完成 · 内存值分析已完成");
  assert.match(await page.locator("#analysis-detail").textContent(), /38 个 MLOAD 中，26 个可直接取值/);
  await checkFolding(page, fullText);
  assert.match(fullText, /^\s*storageHead\d+ = evm\.sload\(/m);
  assert.match(fullText, /^\s*length\d+ = /m);
  assert.match(fullText, /^\s*wordCount\d+ = /m);
  assert.match(fullText, /^\s*paddedLength\d+ = /m);
  assert.doesNotMatch(fullText, /bytes_generate\(/);
  await checkByteLocalHelp(page, fullText);
  await checkOverlayFolding(page, fullText);
  const detailButton = page.locator("#byte-details");
  const detailLines = fullText.split("\n");
  const detailHead = detailLines.findIndex(line => /^\s*\w+ = (?:layout_checks|overlay_slice)\($/.test(line));
  assert.ok(detailHead >= 0, "WETH must expose its exact remaining layout details");
  const firstLayoutDetail = page.locator(`.line[data-n="${detailHead + 2}"]`);
  assert.ok(await firstLayoutDetail.isVisible());
  await detailButton.click();
  assert.equal(await detailButton.getAttribute("aria-pressed"), "true");
  assert.ok(await firstLayoutDetail.isHidden());
  const builderLine = page.locator(".line").filter({hasText: /bytes\d+ = bytes\d+ \+\+ be32\(evm\.sload\(/}).first();
  assert.ok(await builderLine.isVisible(), "focusing the layout must not hide the byte-producing loop");
  for (const selector of ["06fdde03", "95d89b41"]) {
    const start = detailLines.findIndex(line => line.trim() === `0x${selector} => {`);
    assert.ok(start >= 0, "could not find WETH getter in structured listing");
    const padding = detailLines[start].match(/^\s*/)[0];
    const end = detailLines.findIndex((line, index) => index > start && line === padding + "}");
    assert.ok(end > start, "WETH getter is missing its closing brace");
    const arm = detailLines.slice(start + 1, end);
    assert.ok(arm.some(line => /abi_dynamic_frame\(offset_word=/.test(line)),
      `getter 0x${selector} did not benefit from framing`);
    const shown = await page.locator(".line:not([hidden])").evaluateAll(
      (rows, [lo, hi]) => rows.filter(row => +row.dataset.n - 1 > lo && +row.dataset.n - 1 < hi).length,
      [start, end]);
    assert.ok(shown < arm.length, `getter 0x${selector} did not lose any layout-detail rows`);
    console.log(`WETH ${selector} structured getter: ${shown}/${arm.length} body rows in focused view`);
  }
  await detailButton.click();
  assert.ok(await firstLayoutDetail.isVisible());
  assert.match(fullText, /evm\.sstore\(keccak256\(be32\(v368\) \+\+ be32\(keccak256\(be32\(msg\.sender\) \+\+ be32\(4\)\)\)\), v377\)/);
  assert.match(fullText, /v499 = \(0xffffffffffffffffffffffffffffffffffffffff & evm\.calldataload\(4\)\)/);
  assert.match(fullText, /log2\(be32\(msg\.value\),/);
  const withdraw = fullText.split("0x2e1a7d4d => {")[1].split("stop")[0];
  assert.ok(withdraw.includes("log2(be32(v598),"));
  assert.ok(!withdraw.includes("v2716 = mload("));
  // The zero output window does not imply empty returned data. Keep the
  // same call effect and success guard, bind its full immutable snapshot,
  // and fold the actual empty input instead of demanding dead write fields.
  assert.match(withdraw, /\(v2724, returndata2724\) = evm\.call\(\s+gas=\(iszero\(v598\) \* 0x8fc\),\s+target=msg\.sender,\s+value=v598,\s+input_data=empty\s+\)\s+require\(v2724 != 0, failure_data = empty\)/);
  assert.doesNotMatch(withdraw, /input_offset=|input_size=|output_offset=|output_size=/);
  const callRow = page.locator(".line").filter({hasText: "(v2724, returndata2724) = evm.call("});
  const inputData = page.locator(".line code").filter({hasText: /^\s*input_data=empty$/}).first();
  await callRow.getByRole("button").click();
  assert.ok(await inputData.isHidden());
  assert.ok(await page.locator(".line").filter({hasText: "require(v2724 != 0, failure_data = empty)"}).isVisible());
  assert.ok(await page.locator(".line").filter({hasText: "log2(be32(v598),"}).isVisible());
  await callRow.getByRole("button").click();
  assert.ok(await inputData.isVisible());
  await callRow.getByText("returndata2724", {exact: true}).click();
  assert.match(await page.locator("#symbol-help").textContent(), /PC 2724.*完整返回数据快照.*同一元组.*不是 output_size.*后续调用不会改变/);
  await callRow.getByText("v2724", {exact: true}).click();
  assert.match(await page.locator("#symbol-help").textContent(), /PC 2724/);
  assert.doesNotMatch(withdraw, /word@|otherwise|cell\[/);
  const storageWord = page.locator(".line").filter({hasText: "storageHead1249 = evm.sload(0)"}).getByText("storageHead1249", {exact: true});
  await storageWord.click();
  assert.match(await page.locator("#symbol-help").textContent(), /PC 1249/);
  const byteValue = page.locator(".line code").filter({hasText: /^\s*bytes\d+ =/}).first();
  await byteValue.scrollIntoViewIfNeeded();
  await byteValue.locator(".reg", {hasText: /^bytes\d+$/}).first().click();
  assert.match(await page.locator("#symbol-help").textContent(), /字节值/);
  // The loop must produce its result inside the displayed body. A prebuilt
  // storage_words_at followed by an otherwise empty loop is not sufficient.
  assert.doesNotMatch(fullText, /storage_words_at\(/);
  const byteLoopHeaders = fullText.match(/^\s*for \((i\d+) = 0; \1 < (?:wordCount|v)\d+; \1 \+= 1\) \{/gm) || [];
  // Storage reads construct new values; copying a complete immutable value
  // is the identity and must not reintroduce a second accumulator loop.
  assert.equal(byteLoopHeaders.length, 2);
  assert.doesNotMatch(fullText, /sourceBytes\d+ =|chunk(?:241|794) =/);
  const byteLoop = page.locator(".line").filter({hasText: "for (i1366 ="});
  // The storage read is the append's actual RHS. Do not require one-use key,
  // count or chunk aliases merely to obtain foldable rows or help tokens.
  const appended = page.locator(".line code").filter({hasText:
    /^\s*(bytes\d+) = \1 \+\+ be32\(evm\.sload\(add256\(v1364, i1366\)\)\)$/});
  assert.equal(await appended.count(), 1);
  await byteLoop.scrollIntoViewIfNeeded();
  assert.ok(await appended.isVisible());
  await byteLoop.getByRole("button").click();
  assert.ok(await appended.isHidden());
  await byteLoop.getByRole("button").click();
  await appended.locator(".reg", {hasText: /^bytes\d+$/}).first().click();
  assert.match(await page.locator("#symbol-help").textContent(), /字节值/);
  stage("WETH unrestricted structured interactions passed");
  await page.locator("#tab-sourceOrder").click();
  stage("WETH unrestricted source selected");
  const sourceText = await expectListing("sourceOrder", ["--source-order"]);
  prefetchListing(["--ssa"], "unrestricted");
  checkReadingWidth(sourceText, "WETH source order");
  checkSampleBindings(sourceText, "WETH source order");
  assert.doesNotMatch(sourceText, /\b(?:mload|mstore|mstore8|mcopy)\(|memory\[|cell\[|word_at\(/);
  assert.doesNotMatch(sourceText, /storage_words_at\(/);
  assert.equal((sourceText.match(/^\s*for \((i\d+) = 0; \1 < (?:wordCount|v)\d+; \1 \+= 1\) \{/gm) || []).length, 2);
  assert.doesNotMatch(sourceText, /sourceBytes\d+ =|chunk(?:241|794) =/);
  assert.doesNotMatch(sourceText, /bytes_generate\(/);
  await checkByteLocalHelp(page, sourceText);
  await checkOverlayFolding(page, sourceText);
  stage("WETH unrestricted source interactions passed");
  await page.locator("#tab-sourceOrder").press("ArrowRight");
  stage("WETH unrestricted SSA selected");
  await expectListing("ssa", ["--ssa"]);
  assert.equal(await page.locator(".fold").count(), 0);
  const tail = page.locator(".line").filter({hasText: "@3101 v3101 = DELEGATECALL"});
  await tail.scrollIntoViewIfNeeded();
  await tail.locator(".prim", {hasText: "DELEGATECALL"}).waitFor();
  const entry = page.locator(".line").filter({hasText: "@1644 JUMP "});
  await entry.scrollIntoViewIfNeeded();
  await entry.getByText("in@1403[2]", {exact: true}).click();
  assert.match(await page.locator("#symbol-help").textContent(), /进入 PC 1403.*第 3 项/);
  assert.equal(new URL(page.url()).searchParams.get("view"), "ssa");
  assert.equal(codeReads, 1);
  await page.locator("#address").fill("0x123");
  await page.locator("#address").press("Enter");
  await page.locator("#address-error:visible").waitFor();
  assert.ok(await page.locator("#analysis").isHidden());
  assert.equal(codeReads, 1);
  await page.locator("#address").fill("0x" + "0".repeat(40));
  await page.locator("#address").press("Enter");
  await page.getByText("该地址在所查区块没有运行时字节码。").waitFor();
  assert.ok(await page.locator("#copy").isDisabled());
  await page.getByRole("button", {name:"WETH9"}).click();
  await expectListing("structured", []);
  stage("empty-address recovery passed");
  // The same runtime has two reading projections. A profile change must not
  // reuse the other profile's cached listing, whereas changing only the tab
  // (including history navigation) can reuse the current response.
  const readsBeforeContext = codeReads;
  prefetchListing([], "evm64");
  const boundedResult = waitForDecompile(weth, "evm64");
  stage("WETH bounded request");
  await page.locator("#reading-context").selectOption("evm64");
  const boundedMetadata = await (await boundedResult).json();
  stage("WETH bounded response");
  const boundedText = await expectListing("structured", []);
  prefetchListing(["--source-order"], "evm64");
  assert.equal(boundedMetadata.listing.readingContext, "evm64");
  assert.equal(boundedMetadata.listing.codeHash, metadata.listing.codeHash);
  assert.equal(boundedMetadata.blockHash, metadata.blockHash);
  assert.equal(new URL(page.url()).searchParams.get("context"), null);
  assert.equal(new URL(page.url()).searchParams.get("view"), null);
  assert.match(boundedText, /^\/\/ Reading assumptions: Osaka; fresh invocation; entry\.gas < 2\^64\.$/m);
  checkReadingWidth(boundedText, "WETH bounded structured");
  checkSampleBindings(boundedText, "WETH bounded structured");
  checkTransferCopies(boundedText);
  checkBoundedStringGetters(boundedText);
  assert.equal(codeReads, readsBeforeContext + 1);
  await page.locator("#tab-sourceOrder").click();
  const boundedSource = await expectListing("sourceOrder", ["--source-order"]);
  checkReadingWidth(boundedSource, "WETH bounded source order");
  checkSampleBindings(boundedSource, "WETH bounded source order");
  assert.doesNotMatch(boundedSource, /overlay_slice\(|layout_checks\(/,
    "bounded source-order listing restored an unreachable layout fallback");
  assert.equal(new URL(page.url()).searchParams.get("view"), "sourceOrder");
  assert.equal(new URL(page.url()).searchParams.get("context"), null);
  assert.equal(codeReads, readsBeforeContext + 1);
  stage("history back to bounded structured requested");
  await page.goBack();
  stage("history back to bounded structured navigated");
  assert.equal(await readListing("structured"), boundedText);
  assert.equal(await page.locator("#reading-context").inputValue(), "evm64");
  assert.equal(codeReads, readsBeforeContext + 1, "tab history unnecessarily refetched the runtime");
  stage("history back to bounded structured matched");
  const previousContext = waitForDecompile(weth, "unrestricted");
  await page.goBack();
  stage("history back to unrestricted navigated");
  assert.equal((await (await previousContext).json()).listing.readingContext, "unrestricted");
  stage("history back to unrestricted response");
  assert.equal(await readListing("structured"), fullText);
  assert.equal(await page.locator("#reading-context").inputValue(), "unrestricted");
  assert.equal(new URL(page.url()).searchParams.get("context"), "unrestricted");
  stage("history back to unrestricted matched");
  const nextContext = waitForDecompile(weth, "evm64");
  await page.goForward();
  stage("history forward to bounded navigated");
  assert.equal((await (await nextContext).json()).listing.readingContext, "evm64");
  stage("history forward to bounded response");
  assert.equal(await readListing("structured"), boundedText);
  assert.equal(await page.locator("#reading-context").inputValue(), "evm64");
  assert.equal(codeReads, readsBeforeContext + 3);
  stage("history forward to bounded matched");
  const restoredContext = waitForDecompile(weth, "unrestricted");
  await page.locator("#reading-context").selectOption("unrestricted");
  stage("WETH unrestricted restoration selected");
  assert.equal((await (await restoredContext).json()).listing.readingContext, "unrestricted");
  stage("WETH unrestricted restoration response");
  assert.equal(await readListing("structured"), fullText);
  assert.equal(new URL(page.url()).searchParams.get("context"), "unrestricted");
  assert.equal(codeReads, readsBeforeContext + 4);
  stage("WETH unrestricted restoration matched");
  prefetchListing([], "unrestricted", "Tests/Fixtures/router02.hex");
  stage("Router request");
  await page.getByRole("button", {name: "Uniswap V2 Router02"}).click();
  await page.waitForFunction(() => !document.querySelector("#listing").hidden &&
    document.querySelector("#meta-address").textContent === "0x7a250d5630b4cf539739df2c5dacb4c659f2488d" &&
    document.querySelector("#editor").getAttribute("aria-busy") === "false");
  stage("Router response rendered");
  assert.equal(await page.locator("#analysis-status").textContent(), "反编译已完成 · 内存值分析已完成");
  assert.match(await page.locator("#analysis-detail").textContent(), /执行 IR 的 347 个 MLOAD 中，64 个可直接取值/);
  assert.match(await page.locator("#analysis-detail").textContent(), /源顺序视图保留 22 个普通 mload、1 个普通 mstore/);
  const routerOutput = await expectListing("structured", [], "Tests/Fixtures/router02.hex");
  prefetchListing(["--source-order"], "unrestricted", "Tests/Fixtures/router02.hex");
  checkReadingWidth(routerOutput, "Router structured");
  checkSampleBindings(routerOutput, "Router structured");
  assert.ok((routerOutput.match(/return_bytes\(be32\(/g) || []).length >= 2,
    "residual memory erased the existing Router constant returns");
  const packedPair = routerOutput.match(/packed16682 = memory\.allocatePacked\(at=0x80, data=abi\.encodePacked\(address\((value\d+)\), address\((value\d+)\)\), cursor_slot=0x40,\s*trailing_bytes=12\)/);
  assert.ok(packedPair, "the reported Router branch should pack exactly two addresses at the known base");
  assert.notEqual(packedPair[1], packedPair[2]);
  assert.ok(routerOutput.slice(0, packedPair.index).includes(`(${packedPair[2]}, ${packedPair[1]}) = (`),
    "packed addresses lost their order relative to the incoming branch tuple");
  assert.match(routerOutput, /packed16808 = memory\.allocatePacked\(at=0xc8, data=abi\.encodePacked\(bytes1\(0xff\), address\(0x5c69bee701ef814a2b6a3edd4b1652cb9cc5aa6f\),\s*bytes32\(v16682\),/);
  assert.match(routerOutput, /mem64 = packed16808\.next\s+v16808 = keccak256\(packed16808\.data\)/);
  assert.match(routerOutput, /packed16682 = memory\.packWords\(base=v16601, header_offset=0, cursor_slot=0x40,/);
  assert.doesNotMatch(routerOutput, /bytePart16662_|byteScalar16650_|byteScalar16660_/);
  const allocation = page.locator(".line .prim").filter({hasText: /^memory\.allocatePacked$/}).first();
  assert.match(await allocation.getAttribute("title"), /长度头.*游标/);
  checkRouterReadBindings(routerOutput);
  checkRouterInvalidPaths(routerOutput);
  assert.match(routerOutput, /require\(v535 != 0xc02aaa39b223fe8d0a0e5c4f27ead9083c756cc2, on_fail \{\s*revert Error\("UniswapV2Library: IDENTICAL_ADDRESSES"\)\s*\}\)/);
  assert.match(routerOutput, /abi\.errorFrame\("UniswapV2Library: IDENTICAL_ADDRESSES", cursor_slot=0x40, body=copy, padding=preserve\(27\),/);
  const frameOperator = page.locator(".line .prim").filter({hasText: /^abi\.errorFrame$/}).first();
  assert.match(await frameOperator.getAttribute("title"), /入口内存.*未写的填充/);
  assert.equal((routerOutput.match(/abi\.encodeWithSignature\(\s*"Error\(string\)", "UniswapV2Library: IDENTICAL_ADDRESSES"\), 0, 105\), memory\[0x1a6,\s*length=27\]/g) || []).length, 3);
  assert.match(routerOutput, /revert Error\("UniswapV2Router: INSUFFICIENT_A_AMOUNT"\)/);
  assert.match(routerOutput, /revert Error\("UniswapV2Router: INSUFFICIENT_B_AMOUNT"\)/);
  const largeBlock = page.locator(".line").filter({hasText: "if 0x8803dbee > v18 {"}).getByRole("button");
  await largeBlock.click();
  assert.ok(await page.locator(".line[hidden]").count() > 768);
  assert.ok(await page.locator(".line").filter({hasText: "if 0xc45a0155 > v18 {"}).isVisible());
  await largeBlock.press("Enter");
  assert.doesNotMatch(routerOutput, /(?:stack|in)@\d+\[/);
  // Exercise the scalar/byte boundary on the real regression reported by the
  // reader. Generic Lean fixtures separately test aliases, use multiplicity,
  // physical GAS adjacency, and return-data changes across every call family.
  assert.match(routerOutput, /bytes20278 = be32\(v3374\)/);
  assert.match(routerOutput, /field20278 = v3374[\s\S]*?frame20373 = memory\.abiFrame\(at=0x80, cursor_slot=0x40, fields=abi\.encodeWithSelector\(0xe6a43905, field20278, field20286\)/);
  assert.match(routerOutput, /bytes20286 = be32\(0xc02aaa39b223fe8d0a0e5c4f27ead9083c756cc2\)/);
  checkRouterCallSnapshots(routerOutput);
  const routerCall = page.locator(".line").filter({hasText: "(v20373, returndata20373) = evm.staticcall("}).first();
  await routerCall.scrollIntoViewIfNeeded();
  await routerCall.locator(".reg", {hasText: /^returndata20373$/}).click();
  assert.match(await page.locator("#symbol-help").textContent(), /PC 20373.*完整返回数据快照.*同一元组/);
  for (const [name, hint] of [["word_array_at", "长度头"], ["word_after_stores", "覆盖字节"]]) {
    const row = page.locator(".line").filter({hasText: name + "("}).first();
    await row.scrollIntoViewIfNeeded();
    await row.locator(".prim", {hasText: new RegExp("^" + name + "$")}).first().click();
    assert.ok((await page.locator("#symbol-help").textContent()).includes(hint));
  }
  assert.doesNotMatch(routerOutput, /^\s*v(?:20273|20281|20372|20398) =/m);
  assert.match(routerOutput, /v535 = \(0xffffffffffffffffffffffffffffffffffffffff & evm\.calldataload\(4\)\)/);
  // A required block interface may copy these already sampled arguments
  // between the read and guard. Permit only this exact pure tuple, so a new
  // read or effect cannot silently cross the original ordering boundary.
  assert.match(routerOutput, /v12118 = [^\n]+\n(?:[ \t]+\(local\d+, local\d+\) = \(0xc02aaa39b223fe8d0a0e5c4f27ead9083c756cc2, v535\)\n)?[ \t]+require\(v535 != 0xc02aaa39b223fe8d0a0e5c4f27ead9083c756cc2,/);
  assert.match(routerOutput, /if 0xc02aaa39b223fe8d0a0e5c4f27ead9083c756cc2 != msg\.sender \{\n\s+invalid\(0xfe\)\n/);
  assert.doesNotMatch(routerOutput, /evm \{ invalid\(/);
  const invalid = page.locator(".line").filter({hasText: "invalid(0xfe)"}).first();
  await invalid.scrollIntoViewIfNeeded();
  await invalid.locator(".kw", {hasText: /^invalid$/}).waitFor();
  const formal = /    block @(\d+)\([^\n]*?\b(arg\d+)\b/.exec(routerOutput);
  if (formal) {
    const signature = page.locator(".line").filter({hasText: "block @" + formal[1] + "("}).last();
    await signature.scrollIntoViewIfNeeded();
    await signature.getByText(formal[2], {exact: true}).click();
    assert.ok((await page.locator("#symbol-help").textContent()).includes("PC " + formal[1]));
  }
  await page.locator("#tab-sourceOrder").click();
  stage("Router source selected");
  const routerSource = await expectListing("sourceOrder", ["--source-order"], "Tests/Fixtures/router02.hex");
  checkReadingWidth(routerSource, "Router source order");
  checkSampleBindings(routerSource, "Router source order");
  checkRouterInvalidPaths(routerSource);
  assert.match(routerSource, /v16531 = word_array_at\(/);
  assert.match(routerSource, /v18252 = word_array_at\(/);
  await page.locator("#tab-structured").click();
  stage("Router interactions passed; joined scalar fixture requested");
  // A complete scalar region has visible producing assignments. Keep its
  // tooltip coverage independent of Router's conservative memory fallback.
  await page.locator("#address").fill(joined);
  await page.locator("#address").press("Enter");
  await page.waitForFunction((address) => !document.querySelector("#listing").hidden &&
    document.querySelector("#meta-address").textContent === address &&
    document.querySelector("#editor").getAttribute("aria-busy") === "false", joined);
  stage("joined scalar fixture ready");
  const scalarOutput = (await page.locator(".line code").allTextContents()).join("\n");
  checkReadingWidth(scalarOutput, "Joined scalar structured");
  assert.ok(scalarOutput.includes("mem64 = 0x60") && scalarOutput.includes("mem64 = evm.calldataload(0)"));
  const memJoin = page.locator(".line").filter({hasText: "v22 = mem64"});
  await memJoin.getByText("mem64", {exact: true}).click();
  assert.match(await page.locator("#symbol-help").textContent(), /偏移 64.*当前路径/);
  const dynamicExpected = prefetchCLI([dynamicCode], [], "unrestricted");
  stage("joined scalar interactions passed; dynamic bytes fixture requested");
  await page.locator("#address").fill(dynamicBytes);
  await page.locator("#address").press("Enter");
  await page.waitForFunction((address) => !document.querySelector("#listing").hidden &&
    document.querySelector("#meta-address").textContent === address &&
    document.querySelector("#editor").getAttribute("aria-busy") === "false", dynamicBytes);
  stage("dynamic bytes fixture ready; awaiting complete CLI output");
  const byteOutput = (await page.locator(".line code").allTextContents()).join("\n");
  checkReadingWidth(byteOutput, "Dynamic bytes structured");
  assert.equal(byteOutput + "\n", await expectedText(dynamicExpected));
  stage("dynamic bytes full CLI comparison passed");
  assert.match(byteOutput, /bytes\d+ = calldata\[/);
  assert.match(byteOutput, /return_bytes\(bytes\d+\)/);
  assert.doesNotMatch(byteOutput, /calldatacopy\(|memory\[/);
  await page.locator(".line code").filter({hasText: /^return_bytes\(bytes\d+\)$/})
    .locator(".reg", {hasText: /^bytes\d+$/}).click();
  assert.match(await page.locator("#symbol-help").textContent(), /字节值.*不会重新读取/);
  stage("dynamic bytes interactions passed; indirect fixture requested");
  await page.locator("#address").fill(indirect);
  await page.locator("#address").press("Enter");
  await page.getByText("反编译已完成 · 内存值分析未完成", {exact: true}).waitFor();
  assert.match(await page.locator("#analysis-detail").textContent(), /PC 2.*129 个合法目标.*128.*带后备/);
  assert.ok(await page.locator("#listing").isVisible());
  stage("indirect fixture ready");

  // This UI-only response exercises signatures that require actual wrapping.
  // The real WETH/dynamic-byte listings above remain checked against the CLI.
  // A continued declaration must keep skip(n) and anonymous-slot positions.
  const blockFirst = Array.from({length: 18}, (_, i) => `arg${i + 1}`);
  const instructionFirst = Array.from({length: 12}, (_, i) => `operand${i + 1}`);
  assert.ok(("    block @700(" + [...blockFirst, "arg19", "skip(3)", "arg20", "_", "arg21"].join(", ") + ")").length > 160);
  assert.ok(("    instruction @701(" + [...instructionFirst, "skip(2)", "operand15"].join(", ") + ")").length > 160);
  const signatureText = [
    "v900 = arg20", "v901 = operand15", "returnEnd = 0x80", "", "source parameters {",
    "    block @700(" + blockFirst.join(", ") + ",",
    "        arg19, skip(3), arg20, _, arg21)",
    "    instruction @701(" + instructionFirst.join(", ") + ",",
    "        skip(2), operand15)", "}", "",
    // Keep ordinary standalone ] folding covered alongside the real WETH
    // overlays, whose shared-prefix form has a conditional continuation.
    "byteLayout904_0 = layout_checks(",
    "    nat(0) <= nat(1),",
    "    nat(1) <= nat(2)",
    ")",
    "bytes902 = be32(0)",
    "chunk906 = be32(1)",
    "bytePart905_0 = pad_right_32(pad_slice(bytes902, 0, 1))",
    "bytePart903_0 = overlay_slice(",
    "    start=0, length=0x20,",
    "    background=empty, writes=[",
    "        linear(at=0, data=bytes902),",
    "        word_starts_wrap(at=0x20, data=bytes902),",
    "    ]",
    ")",
    "return_bytes(bytePart903_0)"
  ].join("\n");
  checkReadingWidth(signatureText, "Continued parameter fixture");
  const route = new RegExp(`/api/decompile\\?address=${multilineInputs}&context=unrestricted$`);
  await page.route(route, request => request.fulfill({
    status: 200, contentType: "application/json",
    body: JSON.stringify({...metadata, address: multilineInputs,
      listing: {...metadata.listing, structured: signatureText, sourceOrder: signatureText}})
  }));
  stage("multiline fixture requested");
  await page.locator("#address").fill(multilineInputs);
  await page.locator("#address").press("Enter");
  await page.waitForFunction(address => !document.querySelector("#listing").hidden &&
    document.querySelector("#meta-address").textContent === address &&
    document.querySelector("#editor").getAttribute("aria-busy") === "false", multilineInputs);
  assert.equal((await page.locator(".line code").allTextContents()).join("\n"), signatureText);
  stage("multiline fixture ready and matched");
  await checkOverlayFolding(page, signatureText, false);
  const padPrimitive = page.locator(".line code").filter({hasText: /^bytePart905_0 =/})
    .locator(".prim", {hasText: /^pad_right_32$/});
  await padPrimitive.click();
  assert.match(await page.locator("#symbol-help").textContent(), /右侧追加最少的零字节.*32 的倍数.*空序列.*已经对齐.*保持原样/);
  await page.locator(".line code").filter({hasText: /^chunk906 =/})
    .locator(".reg", {hasText: /^chunk906$/}).click();
  assert.match(await page.locator("#symbol-help").textContent(), /当前这一轮产生/);
  const guardHeading = page.locator(".line").filter({hasText: "byteLayout904_0 = layout_checks("});
  const guardOperand = page.locator(".line").filter({hasText: "nat(0) <= nat(1),"});
  const guardClose = page.locator(`.line[data-n="${signatureText.split("\n").findIndex(line => line === "    nat(1) <= nat(2)") + 2}"]`);
  const afterGuard = page.locator(".line").filter({hasText: "bytes902 = be32(0)"});
  await guardHeading.scrollIntoViewIfNeeded();
  await guardHeading.getByRole("button").click();
  assert.ok(await guardOperand.isHidden());
  assert.ok(await guardClose.isHidden(), "folded layout checks left their closing ) visible");
  assert.ok(await afterGuard.isVisible());
  await guardHeading.getByRole("button").click();
  assert.ok(await guardOperand.isVisible());
  assert.ok(await guardClose.isVisible());
  await page.locator("#byte-details").click();
  assert.equal(await page.locator("#byte-details").getAttribute("aria-pressed"), "true");
  assert.ok(await guardOperand.isHidden(), "layout details did not fold the explicit multi-condition guard");
  assert.ok(await guardClose.isHidden());
  assert.ok(await afterGuard.isVisible());
  await page.locator("#byte-details").click();
  assert.ok(await guardOperand.isVisible());
  assert.ok(await guardClose.isVisible());
  await page.locator(".line code").filter({hasText: /^v900 = arg20$/})
    .locator(".reg", {hasText: /^arg20$/}).click();
  assert.match(await page.locator("#symbol-help").textContent(), /PC 700.*第 23 个操作数/);
  await page.locator(".line code").filter({hasText: /^v901 = operand15$/})
    .locator(".reg", {hasText: /^operand15$/}).click();
  assert.match(await page.locator("#symbol-help").textContent(), /PC 701.*第 15 个操作数/);
  // Byte-valued RETURN may remove the old end-pointer variable entirely.
  // Keep this tooltip regression on an explicit synthetic producer instead.
  await page.locator(".line code").filter({hasText: /^returnEnd = 0x80$/})
    .locator(".reg", {hasText: /^returnEnd$/}).click();
  assert.match(await page.locator("#symbol-help").textContent(), /返回数据.*结束偏移/);
  await page.unroute(route);
  assert.deepEqual(errors, []);
  stage("all browser assertions passed");
});

test("inspect the complete contextual Router listing and its original analysis duration", {timeout: watchdog(180000)}, async (t) => {
  const code = (await readFile(core + "Tests/Fixtures/router02.hex", "utf8")).trim();
  const port = await startWorkbench(t, (account) => account === router ? "0x" + code : "0x");
  const origin = "http://127.0.0.1:" + port;
  const query = "?address=" + router + "&context=unrestricted&detail=contextual";
  // The first contextual analysis can exceed the fixed headers timer
  // of Node's fetch on a throttled runner. Apply the same bounded
  // watchdog to this cold response and the surrounding browser test.
  const client = await request.newContext({timeout: watchdog(180000)});
  t.after(() => client.dispose());
  const reply = await client.get(origin + "/api/decompile" + query);
  assert.equal(reply.status(), 200);
  const cold = await reply.json();
  assert.equal(cold.cacheHit, false);
  assert.ok(cold.analysisMs > 0);
  assert.equal(cold.listing.memoryDetail, "contextual");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport: {width: 390, height: 844}});
  await page.goto(origin + "/decompiler" + query);
  await page.waitForFunction(() => !document.querySelector("#listing").hidden &&
    document.querySelector("#editor").getAttribute("aria-busy") === "false");
  const text = cold.listing.structured;
  assert.equal(await page.locator("#memory-detail").inputValue(), "contextual");
  assert.match(await page.locator("#analysis-time").textContent(), /缓存结果/);
  checkSampleBindings(text, "contextual Router");
  checkRouterReadBindings(text);
  assert.match(text, /revert Error\("UniswapV2Router: INSUFFICIENT_A_AMOUNT"\)/);
  assert.match(text, /revert Error\("UniswapV2Router: INSUFFICIENT_B_AMOUNT"\)/);
  checkRouterCallSnapshots(text);
  await checkRegionHelp(page, text);
  await checkCompactImageHelp(page, text);
  await page.locator("#tab-sourceOrder").click();
  await checkRegionHelp(page, cold.listing.sourceOrder);
});

// Lean establishes the production result. This exercises separate integration
// boundaries: native JSON, HTTP, exact DOM text, download bytes and navigation.
test("formal and HIR-only artifacts preserve identity, source ranges and downloads",
    {timeout: watchdog(45000)}, async t => {
  const source = "0x60015f5260205ff3";
  const port = await startWorkbench(t, account => account === weth ? source : "0x");
  const origin = "http://127.0.0.1:" + port;
  const api = origin + "/api/artifact";
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport: {width: 1180, height: 800}});
  const errors = [];
  page.on("pageerror", e => errors.push(e.message));
  const cli = (...args) => new Promise((resolve, reject) => {
    execFile(core + ".lake/build/bin/decompile", args, {cwd: core, encoding: "utf8"},
      (err, stdout) => err ? reject(err) : resolve(stdout));
  });
  const downloaded = async id => {
    const promise = page.waitForEvent("download");
    await page.locator(id).click();
    const path = await (await promise).path();
    return {path, text: await readFile(path, "utf8")};
  };
  for (const [query, options] of [
    ["?source=0x0", {}],
    ["?address=" + weth, {}],
    ["?source=0x00&address=" + weth + "&blockHash=" + header, {}],
    ["?source=0x00", {method: "POST", body: source}],
    ["", {method: "POST", body: "0x11g0"}]
  ]) assert.equal((await fetch(api + query, options)).status, 400);
  const expected = await cli("--artifact", source);
  const artifact = JSON.parse(expected);
  const pinned = await fetch(api + "?address=" + weth + "&blockHash=" + header);
  assert.equal(pinned.status, 200);
  assert.deepEqual((await pinned.json()).artifact, artifact);
  await page.goto(origin + "/decompiler?address=" + weth);
  await page.locator("#inspect-address").click();
  const code = page.locator("#formal-code");
  const gas = page.locator("#toggle-gas");
  await code.waitFor();
  assert.equal(artifact.formal.reading + "\n", await cli(source));
  assert.equal(artifact.formal.text, await cli("--formal", source));
  assert.equal(await code.textContent(), artifact.formal.reading);
  assert.match(await page.locator("#formal-status").textContent(), /已认证/);
  assert.match(await page.locator("#mapping-status").textContent(), /尚未独立复核/);
  assert.match(await page.locator("#artifact-input").textContent(), new RegExp(header));
  assert.equal(await gas.getAttribute("aria-pressed"), "false");
  assert.equal(await page.locator(".role-resource").count(), 0);
  const formalDownload = await downloaded("#download-text");
  assert.equal(formalDownload.text, artifact.formal.text);
  await cli("verify-text", formalDownload.path, "--source", source);
  await gas.click();
  assert.equal(await code.textContent(), artifact.formal.text);
  assert.deepEqual(await page.locator(".role-resource").allTextContents(),
    ["3", "2", "memory(3, 0, 32, 0)", "3", "2", "0"]);
  assert.equal(artifact.formal.certificate.rows[2].gas, 6);
  await page.locator(".role-resource").first().click();
  assert.deepEqual(await page.locator("#physical-rows tr.linked").evaluateAll(
    rows => rows.map(row => Number(row.dataset.pc))), [0]);
  await gas.click();
  assert.equal(await code.textContent(), artifact.formal.reading);
  assert.equal((await downloaded("#download-text")).text, formalDownload.text);
  const jsonDownload = await downloaded("#download-json");
  assert.equal(jsonDownload.text + "\n", expected);
  const replay = JSON.parse(await cli("verify", jsonDownload.path, "--source", source));
  assert.equal(replay.ok, true);
  assert.equal(replay.behavior, "certified");
  assert.equal(replay.mapping, "replayed");
  const value = artifact.mapping.find(loc => loc.role === "value");
  const node = page.locator('[data-occurrence="' + value.id + '"]');
  const bytesAt = (text, lo, hi) => Buffer.from(text).subarray(lo, hi).toString("utf8");
  assert.equal(await node.textContent(),
    bytesAt(artifact.formal.reading, value.readingStart, value.readingEnd));
  assert.equal(await node.textContent(), bytesAt(artifact.formal.text, value.start, value.end));
  await node.click();
  assert.match(await page.locator("#origin-links").textContent(), /保守关联/);
  const selectedValues = await page.locator("#physical-rows tr.linked").evaluateAll(
    rows => rows.map(row => Number(row.dataset.pc)));
  assert.deepEqual(selectedValues,
    [...new Set(value.origins.map(o => o.pc))].sort((l, r) => l - r));
  assert.ok(selectedValues.includes(3) && selectedValues.includes(7));
  assert.equal(await page.locator('[data-byte="1"]').getAttribute("class"), "byte-link source-byte");
  assert.equal(await page.locator('[data-byte="0"]').getAttribute("class"), "byte-link");
  await page.locator("#origin-filter").selectOption("operation");
  assert.deepEqual(await page.locator("#physical-rows tr.linked").evaluateAll(
    rows => rows.map(row => Number(row.dataset.pc))), [7]);
  await page.locator('[data-byte="1"]').click();
  assert.ok(await node.evaluate(e => e.classList.contains("linked")));
  await page.locator('[data-hir-index="3"]').click();
  assert.ok(await node.evaluate(e => e.classList.contains("linked")));
  await page.locator("#origin-filter").selectOption("resource");
  assert.equal(await code.textContent(), artifact.formal.text);
  assert.equal(await page.locator(".role-resource.linked").count(), 1);
  assert.equal(await page.locator(".role-resource.linked").textContent(), "memory(3, 0, 32, 0)");
  await page.locator('[data-pc="7"] .asm-link').click();
  assert.equal(await page.locator("#occurrence-links button").count(), 3);
  await page.locator("#back-to-reading").click();
  assert.ok(await page.locator("#listing").isVisible());
  await page.locator("#mode-source").click();
  await page.setViewportSize({width: 390, height: 844});
  await page.locator('[data-runtime="0x61ab"]').click();
  await code.waitFor();
  assert.equal(await code.textContent(), "stop");
  assert.ok(await page.locator("#download-text").isEnabled());
  assert.equal(await page.locator("#physical-rows tr").count(), 1);
  assert.deepEqual(await page.locator(".byte-link").allTextContents(), ["61", "ab"]);
  await gas.click();
  assert.match(await code.textContent(), /@gas\(3\) stop$/);
  assert.equal(await page.locator(".role-resource").count(), 1);
  assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true);
  await page.locator("#raw-source").fill("0xf1");
  await page.locator("#raw-lookup .submit").click();
  await page.locator("#formal-error").waitFor();
  assert.match(await page.locator("#formal-error").textContent(), /PC 0.*缺少操作数/);
  assert.ok(await gas.isHidden());
  assert.ok(await page.locator("#toggle-fullscreen").isHidden());
  assert.ok(await page.locator("#download-text").isDisabled());
  assert.equal(await page.locator("[data-occurrence]").count(), 0);
  await page.locator("#raw-source").fill("0x61a");
  await page.locator("#raw-lookup .submit").click();
  assert.ok(await page.locator("#raw-error").isVisible());
  assert.ok(await page.locator("#artifact").isHidden());
  const sum = "0x60026003015f5360015ff3";
  const computed = await cli("--formal", sum);
  await page.locator('[data-runtime="' + sum + '"]').click();
  await code.waitFor();
  assert.equal((await downloaded("#download-text")).text, computed);
  assert.equal(await code.textContent(), "return pack_bytes<uint8>((3 + 2))");
  await page.locator(".role-value").click();
  assert.ok(await page.locator('[data-pc="4"]').evaluate(e => e.classList.contains("linked")));
  await gas.click();
  assert.equal(await code.textContent(), computed);
  assert.equal(await page.locator(".role-value.linked").count(), 1);
  await page.locator('[data-runtime="' + source + '"]').click();
  await code.waitFor();
  assert.equal(await code.textContent(), artifact.formal.reading);
  assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true);

  // An invalid projection or offset must not borrow an authentic location.
  // Start with a valid download so stale DOM is exercised too.
  const malformed = async (bad, message) => {
    await page.route(api, route => route.fulfill({
      status: 200, contentType: "application/json",
      body: JSON.stringify({analysisMs: 1, artifact: bad})
    }), {times: 1});
    await page.locator('[data-runtime="' + source + '"]').click();
    await page.locator("#artifact-progress").filter({hasText: message}).waitFor();
    assert.ok(await page.locator("#artifact-result").isHidden());
    assert.equal(await page.locator("[data-occurrence]").count(), 0);
  };
  await malformed({...artifact, formal: {...artifact.formal,
    text: artifact.formal.text.replace("@gas(3", "@gas(4")}}, "资源检查点与证书行不一致");
  for (const wrong of ["memory(3, 1, 32, 0)", "memory(3, 0, 31, 0)", "memory(3, 0, 32, 3)"]) {
    await malformed({...artifact, formal: {...artifact.formal,
      text: artifact.formal.text.replace("memory(3, 0, 32, 0)", wrong)}}, "资源检查点与证书行不一致");
  }
  await malformed({...artifact, formal: {...artifact.formal,
    reading: artifact.formal.reading.replace("return", "revert")}},
    "高级语言正文与正式文本不一致");
  await malformed({...artifact, mapping: artifact.mapping.map(loc =>
    loc === value ? {...loc, readingStart: 0} : loc)}, "正式文本与阅读位置不一致");
  // Even if a stale request returns valid JSON, the product must match the
  // exact requested runtime before a source map is displayed.
  await page.route(api, route => route.fulfill({
    status: 200, contentType: "application/json",
    body: JSON.stringify({analysisMs: 1, artifact})
  }));
  await page.locator('[data-runtime="0x61ab"]').click();
  await page.locator("#artifact-progress").filter({hasText: "字节码不一致"}).waitFor();
  assert.ok(await page.locator("#artifact-result").isHidden());
  assert.deepEqual(errors, []);
});

test("a certified branch preserves both source projections and an unsupported WETH arm exposes its verified prefix",
    {timeout: watchdog(45000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const api = origin + "/api/artifact";
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport: {width: 390, height: 844}});
  const errors = [];
  page.on("pageerror", e => errors.push(e.message));
  const source = "0x606060405260043610600d57005b00";
  const response = page.waitForResponse(api);
  await page.goto(origin + "/decompiler?source=" + source);
  const {artifact} = await (await response).json();
  assert.equal(artifact.formal.certificate.kind, "guard");
  const code = page.locator("#formal-code");
  const gas = page.locator("#toggle-gas");
  const linked = () => page.locator("#physical-rows tr.linked").evaluateAll(
    rows => rows.map(row => Number(row.dataset.pc)));
  await code.waitFor();
  assert.equal(await code.textContent(), artifact.formal.reading);
  assert.doesNotMatch(await code.textContent(), /@gas/);
  assert.match(await code.textContent(), /if \(evm\.calldatasize\(\) < 4\)/);
  const statements = code.locator(".role-statement");
  assert.equal(await statements.count(), 3);
  await statements.nth(0).click();
  assert.deepEqual(await linked(), [5, 7, 8, 9, 11]);
  // Both arms say "stop". A text search or a constant offset would link
  // one of them to the wrong PC after hiding the nested gas attributes.
  assert.deepEqual((await statements.allTextContents()).slice(1), ["stop", "stop"]);
  await statements.nth(1).click();
  assert.deepEqual(await linked(), [13, 14]);
  await gas.click();
  assert.equal(await code.textContent(), artifact.formal.text);
  assert.ok((await code.textContent()).match(/@gas\(/g).length > 1);
  assert.ok(await statements.nth(1).evaluate(el => el.classList.contains("linked")));
  assert.deepEqual(await code.locator(".role-resource").allTextContents(), ["3","3","12","3"]);
  await code.locator(".role-resource").nth(2).click();
  assert.deepEqual(await linked(), [4]);
  await statements.nth(2).click();
  assert.deepEqual(await linked(), [12]);
  await gas.click();
  await page.locator('[data-hir-index="13"]').click();
  assert.ok(await statements.nth(1).evaluate(el => el.classList.contains("linked")));
  assert.equal(await code.locator(".linked").count(), 1);

  const submit = async runtime => {
    await page.locator("#raw-source").fill(runtime);
    await page.locator("#raw-lookup .submit").click();
  };
  const reject = async (bad, message) => {
    await page.route(api, route => route.fulfill({
      status: 200, contentType: "application/json",
      body: JSON.stringify({analysisMs: 1, artifact: bad})
    }), {times: 1});
    await submit(bad.source);
    await page.locator("#artifact-progress").filter({hasText: message}).waitFor();
    assert.ok(await page.locator("#artifact-result").isHidden());
    assert.equal(await page.locator("[data-occurrence]").count(), 0);
    assert.equal(await page.locator("#formal-error button").count(), 0);
  };
  await reject({...artifact, formal: {...artifact.formal,
    reading: artifact.formal.reading.replace("stop", "invalid")}}, "高级语言正文与正式文本不一致");
  await reject({...artifact, formal: {...artifact.formal,
    text: artifact.formal.text.replace("3, 3, 12, 3", "3, 3, 13, 3")}}, "资源检查点与证书行不一致");
  const [first, second] = artifact.mapping.slice(-2);
  await reject({...artifact, mapping: artifact.mapping.map(loc => loc === first ?
    {...loc, readingStart: second.readingStart, readingEnd: second.readingEnd} : loc)},
    "正式文本与阅读位置不一致");

  const pending = page.waitForResponse(api);
  const original = (await readFile(core + fixture, "utf8")).trim();
  assert.equal(original.slice(1089 * 2, 1090 * 2), "34");
  await submit("0x" + original.slice(0, 1089 * 2) + "f0" + original.slice(1090 * 2));
  const {artifact: partial} = await (await pending).json();
  assert.equal(partial.formal.status, "hir-only");
  const {selectors, ...guard} = partial.formal.guard;
  assert.deepEqual(guard, {limit: 4, free: "0x60", short: 175, long: 13});
  assert.equal(selectors.length, 11);
  assert.deepEqual(selectors[0], {pc: 54, selector: "0x06fdde03", target: 185});
  assert.deepEqual(selectors.at(-1), {pc: 164, selector: "0xdd62ed3e", target: 980});
  const diagnostic = page.locator("#formal-error");
  await diagnostic.waitFor();
  assert.match(await page.locator("#formal-status").textContent(), /仅入口前缀已验证/);
  assert.equal(await page.locator("#formal-status").getAttribute("data-accepted"), "false");
  assert.doesNotMatch(await diagnostic.textContent(), /PC null/);
  assert.ok(await gas.isHidden());
  assert.ok(await code.isHidden());
  assert.ok(await page.locator("#download-text").isDisabled());
  assert.equal(await page.locator("[data-occurrence]").count(), 0);
  for (const pc of [175, 13]) {
    await diagnostic.getByRole("button", {name: new RegExp("PC " + pc + "$")}).click();
    assert.deepEqual(await linked(), [pc]);
    assert.ok(await page.locator('[data-hir-index="' + pc + '"]').isVisible());
    assert.ok(await page.locator('[data-byte="' + pc + '"]').isVisible());
  }
  const links = diagnostic.getByRole("group", {name: "选择器比较与跳转目标"});
  assert.equal(await links.getByRole("button").count(), 2 * selectors.length);
  assert.match(await diagnostic.textContent(), /函数体尚未验证/);
  for (const {pc, selector, target} of [selectors[0], selectors.at(-1)]) {
    await links.getByRole("button", {name: selector + " · PC " + pc, exact: true}).click();
    assert.deepEqual(await linked(), [pc]);
    assert.equal(await page.locator("tr.linked .asm-link").textContent(), "DUP1");
    await links.getByRole("button", {name: "目标 · PC " + target, exact: true}).click();
    assert.deepEqual(await linked(), [target]);
    assert.equal(await page.locator("tr.linked .asm-link").textContent(), "JUMPDEST");
    assert.ok(await page.locator('[data-hir-index="' + target + '"]').isVisible());
    assert.ok(await page.locator('[data-byte="' + target + '"]').isVisible());
  }
  assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true);
  await reject({...partial, formal: {...partial.formal,
    guard: {...partial.formal.guard, short: 10}}}, "入口条件或分支位置与源字节不一致");
  // A valid JUMPDEST elsewhere must not masquerade as this selector's target.
  for (const changed of [
    [{...selectors[0], target: 980}, ...selectors.slice(1)],
    [{...selectors[0], selector: "0xdd62ed3e"}, ...selectors.slice(1)],
    selectors.slice(0, -1), selectors.slice().reverse()
  ]) {
    await reject({...partial, formal: {...partial.formal, guard: {...guard, selectors: changed}}},
      "选择器比较或跳转目标与源字节不一致");
  }
  // A valid prefix need not have a diagnostic PC or a selector table.
  await page.route(api, route => route.fulfill({
    status: 200, contentType: "application/json",
    body: JSON.stringify({analysisMs: 1, artifact: {...partial,
      formal: {...partial.formal, pc: null, guard: {...guard, selectors: null}}}})
  }), {times: 1});
  await submit(partial.source);
  await diagnostic.waitFor();
  assert.doesNotMatch(await diagnostic.textContent(), /PC null/);
  assert.equal(await diagnostic.getByRole("button").count(), 2);
  assert.equal(await links.count(), 0);
  assert.deepEqual(errors, []);
});

test("raw input pages physical instructions and follows noncontiguous writers without RPC",
    {timeout: watchdog(20000)}, async t => {
  let reads = 0;
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => { reads++; return "0x"; });
  // The code is longer than the HTTP parser's URI limit when hex encoded.
  const longSource = "0x" + "00".repeat(4097);
  const response = await fetch(origin + "/api/artifact", {method: "POST", body: longSource});
  assert.equal(response.status, 200);
  assert.equal((await response.json()).artifact.source, longSource);
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser);
  const errors = [];
  page.on("pageerror", e => errors.push(e.message));
  const source = "0x" + "5f50".repeat(73) + "00";
  await page.goto(origin + "/decompiler?source=" + source);
  await page.locator(".role-statement").last().click();
  assert.equal(await page.locator("#page-number").textContent(), "2 / 2");
  assert.ok(await page.locator('[data-pc="146"]').evaluate(e => e.classList.contains("linked")));
  await page.locator("#prev-page").click();
  await page.locator('[data-hir-index="0"]').click();
  assert.ok(await page.locator(".role-resource.linked").first().isVisible());
  assert.equal(await page.locator("#toggle-gas").getAttribute("aria-pressed"), "true");
  // MSTORE8 at PC 7 overwrites the byte previously written at PC 3.
  await page.locator("#raw-source").fill("0x60aa5f5360bb5f5360015ff3");
  // The input handler updates history synchronously. Inspect the document
  // itself because the browser can deliver the frame URL event after fill.
  assert.equal(await page.evaluate(() => new URL(location.href).searchParams.has("source")), false);
  await page.locator("#raw-lookup .submit").click();
  await page.locator(".role-value").click();
  assert.deepEqual(await page.locator("#physical-rows tr.linked").evaluateAll(
    rows => rows.map(row => Number(row.dataset.pc))), [4, 6, 7, 8, 10, 11]);
  await page.locator('[data-byte="1"]').click();
  assert.equal(await page.locator("#occurrence-links button").count(), 0);
  assert.equal(reads, 0);
  assert.deepEqual(errors, []);
});

test("switching the gas context reloads the same runtime and exports the selected profile",
    {timeout: watchdog(25000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport: {width: 390, height: 844}});
  const api = origin + "/api/artifact", source = "0x60015f5260205ff3";
  const context = page.locator("#artifact-context");
  const bad = await fetch(api + "?context=bad", {method: "POST", body: source});
  assert.equal(bad.status, 400);
  assert.equal((await bad.json()).error.code, "invalid_context");
  for (const [index, profile] of ["evm64", "unrestricted", "evm64"].entries()) {
    const pending = page.waitForResponse(r => r.url().startsWith(api));
    if (!index) await page.goto(origin + "/decompiler?source=" + source);
    else await context.selectOption(profile);
    const response = await pending;
    assert.equal(response.url(), profile === "evm64" ? api : api + "?context=unrestricted");
    assert.equal(response.request().method(), "POST");
    assert.equal(response.request().postData(), source);
    const {artifact} = await response.json();
    assert.equal(artifact.source, source);
    assert.equal(artifact.versions.profile, profile);
    assert.equal(artifact.formal.certificate.profile, profile);
    assert.equal(artifact.formal.text.split("\n")[0], "evm-lang osaka message " + profile);
    await page.locator("#formal-code").waitFor();
    assert.ok(await context.isVisible());
    assert.equal(await context.inputValue(), profile);
    assert.ok(await page.locator("#artifact-time").isVisible());
    assert.equal(await page.locator("#raw-source").inputValue(), source);
    assert.equal(JSON.parse(await page.locator("#artifact-versions").textContent()).profile, profile);
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
    const download = page.waitForEvent("download");
    await page.locator("#download-text").click();
    assert.equal(await readFile(await (await download).path(), "utf8"), artifact.formal.text);
  }
  const back = page.waitForResponse(r => r.url() === api + "?context=unrestricted");
  await page.goBack();
  await back;
  await page.locator("#formal-code").waitFor();
  assert.equal(await context.inputValue(), "unrestricted");
  await page.goto(origin + "/decompiler?source=0x34650400000000005200");
  await page.locator("#formal-code").waitFor();
  assert.match(await page.locator("#formal-status").textContent(), /1 个内存区间/);
  await context.selectOption("unrestricted");
  await page.locator("#formal-code").waitFor();
  assert.doesNotMatch(await page.locator("#formal-status").textContent(), /内存区间/);
});

// The input handler removes the sample link synchronously. The driver's
// cached URL can still refer to the previous entry until it receives the
// same-document navigation. Check both the event and the committed URL.
async function editLinkedExample(page, origin) {
  const field = page.locator("#raw-source");
  const expected = origin + "/decompiler?context=unrestricted";
  await field.evaluate(el => {
    el.addEventListener("input", () => { el.urlAtInput = location.href; }, {once:true});
  });
  await field.fill("0x00");
  assert.equal(await field.evaluate(el => el.urlAtInput), expected);
  await page.waitForURL(expected, {waitUntil:"commit", timeout:watchdog(2500)});
  assert.equal(page.url(), expected);
}

test("pinned language examples need no RPC and a gas change keeps the reading position",
    {timeout: watchdog(30000)}, async t => {
  let reads = 0;
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => { reads++; return "0x"; });
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport: {width: 390, height: 844}});
  const pane = page.locator("#formal-code");
  const sample = "/decompiler?example=weth9";
  await page.setViewportSize({width: 320, height: 568});
  await page.goto(origin + sample);
  await pane.waitFor();
  assert.equal(await page.locator("#raw-source").inputValue(), "0x" + (await readFile(core + fixture, "utf8")).trim());
  const provenance = page.locator("#artifact-input");
  assert.equal(await provenance.textContent(), "内置示例 · WETH9");
  const topBar = await page.locator("#artifact-status").boundingBox();
  assert.ok(topBar.height < 40, JSON.stringify(topBar));
  assert.ok(await page.locator("#artifact-time").isVisible());
  await page.locator("#toggle-gas").click();
  const top = await pane.evaluate(el => { el.scrollTop = el.scrollHeight / 2; return el.scrollTop; });
  assert.ok(top > 0);
  await page.locator("#artifact-context").selectOption("unrestricted");
  await pane.waitFor();
  assert.match(await pane.textContent(), /^evm-lang osaka message unrestricted\n/);
  assert.equal(await pane.evaluate(el => el.scrollTop), top);
  assert.equal(page.url(), origin + sample + "&context=unrestricted");
  assert.equal(await provenance.textContent(), "内置示例 · WETH9");
  await editLinkedExample(page, origin);
  await page.locator("#raw-lookup").evaluate(el => el.requestSubmit());
  await pane.waitFor();
  assert.equal(await provenance.textContent(), "直接输入的运行时代码");
  await page.goto(origin + sample + "&source=0x00");
  await pane.waitFor();
  assert.equal(await provenance.textContent(), "直接输入的运行时代码");
  assert.equal(await pane.textContent(), "stop");
  assert.equal(reads, 0);
});

// Convert a certified UTF-8 interval to displayed text, removing only the shared margin.
function excerpt(source, start, end) {
  const bytes = Buffer.from(source);
  const indent = bytes.subarray(0, start).toString().split("\n").at(-1);
  assert.match(indent, /^ *$/);
  return bytes.subarray(start, end).toString().replaceAll("\n" + indent, "\n");
}

async function checkCallAcrossGas(page, formal, call, arm, full = false) {
  const toggle = page.locator("#toggle-gas");
  for (const [i, gas] of [full, !full, full].entries()) {
    if (i) await toggle.click();
    assert.equal(await toggle.getAttribute("aria-pressed"), String(gas));
    // Identical invocations can recur in one excerpt. Measure both DOM endpoints.
    const actual = await page.locator("#formal-code").evaluate(pane => {
      const mark = CSS.highlights.get("section-target")?.values().next().value;
      if (!mark || !pane.contains(mark.startContainer) || !pane.contains(mark.endContainer)) return null;
      const prefix = new Range();
      prefix.selectNodeContents(pane);
      prefix.setEnd(mark.startContainer, mark.startOffset);
      const from = prefix.toString().length;
      prefix.setEnd(mark.endContainer, mark.endOffset);
      return [from, prefix.toString().length, mark.toString()];
    });
    const [source, start, from, to] = gas ? [formal.text, arm?.start, call.start, call.end] :
      [formal.reading, arm?.readingStart, call.readingStart, call.readingEnd];
    const before = excerpt(source, start ?? 0, from).length;
    const through = excerpt(source, start ?? 0, to);
    assert.deepEqual(actual, [before, through.length, through.slice(before)]);
  }
}

test("an entry passes a parameter after a preserved register and links only the value actually stored",
    {timeout: watchdog(45000)}, async t => {
  // These programs differ by just a SWAP1 in the handler. The tag
  // and the new head cross the edge, while x1 keeps calldatasize.
  const start = "0x36610005565b5f35601c525f51631234567814156100275760043561003b610160526101605156" +
    "5b6100346101605261016051565b5f5f525f5ffd5b";
  const tail = "5f5500" + "5b00".repeat(33);
  let reads = 0;
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => { reads++; return "0x"; });
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport: {width: 320, height: 710}});
  const code = page.locator("#formal-code");
  const errors = [];
  page.on("pageerror", e => errors.push(e.message));
  for (const swap of ["", "90"]) {
    const source = start + swap + tail;
    await page.goto(origin + "/decompiler?source=" + source + "&entry=0x12345678");
    await code.waitFor();
    assert.equal(await page.locator("#section-select").inputValue(), "arm-0");
    assert.match(await code.textContent(), /evm\.calldataload\(4\)/);
    await page.locator("#toggle-abi").click();
    const uses = page.locator("#abi-params .abi-uses button");
    assert.equal(await uses.count(), swap ? 0 : 1);
    if (!swap) {
      await uses.click();
      const highlight = () => code.evaluate(() =>
        CSS.highlights.get("abi-target").values().next().value.toString());
      assert.equal(await highlight(), "evm.sstore(0, x2)");
      await page.locator("#toggle-gas").click();
      assert.equal(await highlight(), "evm.sstore(0, x2)");
    } else {
      await page.locator("#section-select").selectOption("all");
      assert.match(await code.textContent(), /evm\.sstore\(0, x1\)/);
    }
  }
  assert.equal(reads, 0);
  assert.deepEqual(errors, []);
});

test("entry links distinguish a retained selector from a reload after an overlapping store",
    {timeout: watchdog(60000)}, async t => {
  // Each program writes calldata at 28, compares the selector, then
  // overwrites byte 31 before the second comparison. Only the first
  // program carries the original word into that comparison. The unused
  // labels exceed the sparse destination limit and exercise the menu.
  const tail = "5b5f5ffd5b5f5260205ff3" + "5b00".repeat(33);
  const begin = "0x600436101561000c575f5ffd5b5f35601c525f51";
  const saved = begin + "80631234567814156100305750600435610055610160526101605156" +
    "5b5f601f5280638765432114156100515750602435610055610160526101605156" + tail;
  const reloaded = begin + "6312345678141561002e57600435610053610160526101605156" +
    "5b5f601f525f516387654321141561004f57602435610053610160526101605156" + tail;
  let reads = 0;
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => { reads++; return "0x"; });
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport: {width: 390, height: 844}});
  const code = page.locator("#formal-code"), errors = [];
  page.on("pageerror", e => errors.push(e.message));
  for (const source of [saved, reloaded]) {
    await page.goto(origin + "/decompiler?source=" + source + "&entry=0x87654321");
    await code.waitFor();
    const next = page.waitForEvent("download");
    await page.locator("#download-json").click();
    const packet = JSON.parse(await readFile(await (await next).path(), "utf8"));
    assert.equal(packet.source, source);
    const keys = packet.layouts.map(entry => entry.selector);
    if (source === saved) {
      assert.deepEqual(keys, ["0x12345678", "0x87654321"]);
      assert.ok(await page.locator("#entry-notice").isHidden());
      assert.equal(await page.locator("#abi-selector").inputValue(), keys[1]);
      const {branch, params} = packet.layouts[1];
      assert.equal(params[0].offset, 36);
      assert.equal(await code.textContent(),
        excerpt(packet.formal.reading, branch.readingStart, branch.readingEnd));
      assert.match(await code.textContent(), /evm\.calldataload\(36\)/);
      await page.locator("#toggle-gas").click();
      assert.equal(await code.textContent(), excerpt(packet.formal.text, branch.start, branch.end));
    } else {
      assert.deepEqual(keys, ["0x12345678"]);
      assert.ok(await page.locator("#entry-notice").isVisible());
      assert.equal(await code.textContent(), packet.formal.reading);
    }
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
  }
  assert.equal(reads, 0);
  assert.deepEqual(errors, []);
});

test("entry links select the checked Router02 and WETH9 excerpts before the first render",
    {timeout: watchdog(60000)}, async t => {
  let reads = 0;
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => { reads++; return "0x"; });
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser);
  const code = page.locator("#formal-code"), errors = [], api = [];
  page.on("pageerror", e => errors.push(e.message));
  page.on("request", r => { if (r.url().startsWith(origin + "/api/")) api.push(r.url()); });
  const download = async id => {
    const next = page.waitForEvent("download");
    await page.locator(id).click();
    return readFile(await (await next).path(), "utf8");
  };
  for (const [name, key] of [["weth9", "0xA9059CbB"], ["router02", "0x38ed1739"]]) {
    await page.setViewportSize(name === "weth9" ? {width: 320, height: 568} : {width: 1280, height: 800});
    const url = origin + "/decompiler?example=" + name + "&entry=" + key;
    await page.goto(url);
    await code.waitFor();
    assert.equal(await page.evaluate(() => document.activeElement.id), "artifact-title");
    assert.ok(await page.locator("#entry-notice").isHidden());
    assert.ok(await page.locator("#section-back").isDisabled());
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
    assert.equal(await page.locator("#abi-selector").inputValue(), key.toLowerCase());
    const a = JSON.parse(await download("#download-json"));
    assert.equal(await page.locator("#artifact-input").textContent(),
      "内置示例 · " + (name === "weth9" ? "WETH9" : "Router02"));
    assert.equal(a.source, "0x" + (await readFile(core + "Tests/Fixtures/" + name + ".hex", "utf8")).trim());
    const arms = a.layouts.filter(item => item.branch);
    const index = arms.findIndex(item => item.selector === key.toLowerCase());
    assert.ok(index > 0);
    const {selector, branch} = arms[index];
    assert.equal(await page.locator("#section-select").inputValue(), "arm-" + index);
    assert.equal(await code.getAttribute("aria-label"), "入口 " + selector + " · 阅读节选");
    const reading = excerpt(a.formal.reading, branch.readingStart, branch.readingEnd);
    assert.equal(await code.textContent(), reading);
    assert.ok(reading.length < a.formal.reading.length / 4);
    const transfer = [
      "映射 3[调用者] ← 该槽读值 x13 − 参数字 1",
      "映射 3[地址(参数字 0)] ← 该槽读值 x16 + 参数字 1"
    ];
    const writes = async expected => {
      await page.locator("#outline-toggle").click();
      await page.locator('#outline-options [data-group="write"]').click();
      assert.deepEqual(await page.locator("#outline-rows .storage-hint").allTextContents(), expected);
      await page.locator("#outline-toggle").click();
    };
    if (name === "weth9") await writes(transfer);
    if (name === "router02") {
      // Following the length out to the full prelude and back must
      // restore the chain, including the original reference in this arm.
      assert.ok(reading.includes("((x0 - 4) >= 160)"));
      const from = reading.indexOf("x18 != 0");
      assert.ok(from > 0);
      await inspectToken(page, code, "x18", from);
      await page.getByRole("button", {name:"跟踪引用 x0", exact:true}).click();
      await page.getByRole("button", {name:"查看全文声明"}).click();
      assert.match(await page.locator("#term-example").textContent(), /let x0 = evm\.calldatasize\(\)/);
      await page.getByRole("button", {name:"回到引用"}).click();
      assert.equal(await code.textContent(), reading);
      const up = page.getByRole("button", {name:"回到上一层 x18", exact:true});
      assert.equal(await up.count(), 1);
      await up.click();
      assert.match(await page.locator("#term-example").textContent(), /let \(x13, x18\) = f\d+\(x10, x12, x0\)/);
      await page.getByRole("button", {name:"查看声明", exact:true}).click();
      await page.getByRole("button", {name:"回到引用"}).click();
      assert.equal(await page.evaluate(() => CSS.highlights.get("lang-term").values().next().value.toString()), "x18");
      await page.keyboard.press("Escape");
      await page.evaluate(() => getSelection().removeAllRanges());
      await page.setViewportSize({width:390,height:844});
      assert.ok(await page.evaluate(() => {
        const bounds = id => document.getElementById(id).getBoundingClientRect();
        const menu = bounds("section-select"), jump = bounds("section-jump");
        return menu.width >= 185 && jump.width >= 125 && jump.top >= menu.bottom && document.body.scrollWidth <= innerWidth;
      }));
      await page.setViewportSize({width:1280,height:800});
    }
    // Resolve by the checked body and source range. The most reused
    // helper and the caller's lexical names can both change between builds.
    async function checkWordAddress(view) {
      if (name !== "router02") return;
      const fragment = (text, start, end) => Buffer.from(text).subarray(start, end).toString();
      const definition = a.formal.certificate.functions.find(fn => {
        const body = fragment(a.formal.reading, fn.body.readingStart, fn.body.readingEnd);
        return body === "unpack_bytes<uint256>(slice_zero_padded(x0, ((32 + (32 * x1)) + x2), 32))";
      });
      assert.ok(definition && definition.calls.length >= 12);
      const fn = "f" + definition.id;
      const call = definition.calls.find(x => branch.start <= x.start && x.end <= branch.end &&
        /^f\d+\(buffer, x\d+, x\d+\)$/.test(fragment(a.formal.reading, x.readingStart, x.readingEnd)));
      assert.ok(call);
      const read = fragment(a.formal.reading, call.readingStart, call.readingEnd);
      const [, idx, base] = /^f\d+\(buffer, (x\d+), (x\d+)\)$/.exec(read);
      const text = await code.textContent();
      const spelling = view === "text" ? fragment(a.formal.text, call.start, call.end) : read;
      const at = text.indexOf(spelling);
      assert.ok(at >= 0);
      await inspectToken(page, code, fn, at);
      assert.match(await page.locator("#term-summary").textContent(), /按索引读 32 字节/);
      assert.ok((await page.locator("#term-rule").textContent()).includes(base + " + 32 + 32 × " + idx));
      assert.equal(await page.locator("#term-example").textContent(), [
        "x0: bytes ← buffer · 缓冲区", "x1: uint256 ← " + idx + " · 索引", "x2: uint256 ← " + base + " · 基址"
      ].join("\n"));
      await page.getByRole("button", {name:"跟踪引用 " + idx, exact:true}).click();
      assert.match(await page.locator("#term-example").textContent(), /let \(x48\.\.x50\) = /);
      assert.match(await page.locator("#term-summary").textContent(), /第 2 个结果/);
      await page.getByRole("button", {name:"回到上一层 " + fn, exact:true}).click();
      assert.match(await page.locator("#term-summary").textContent(), /按索引读 32 字节/);
      await page.keyboard.press("Escape");
      await page.evaluate(() => getSelection().removeAllRanges());
      assert.equal(await code.textContent(), text);
    }
    // A word comparison and its flag/index variant must resolve the
    // caller's own arguments and result names in either projection.
    async function checkBoundReads(view) {
      if (name !== "router02") return;
      const printed = Buffer.from(a.formal.reading);
      const full = Buffer.from(a.formal.text);
      const text = await code.textContent();
      const load = "unpack_bytes<uint256>(slice_zero_padded(x0, x1, 32))";
      const cases = [
        ["(x2 < " + load + ")", "索引检查"],
        ["(0 < " + load + ")", "非空检查"],
        ["let x2 = " + load + ";\n  ((x2 != 0), (x2 - 1))", "返回非空标志和最后一个索引"]
      ];
      for (const [body, label] of cases) {
        const def = a.formal.certificate.functions.find(f =>
          printed.subarray(f.body.readingStart, f.body.readingEnd).toString() === body);
        assert.ok(def, label);
        const call = def.calls.find(c => branch.start <= c.start && c.end <= branch.end);
        assert.ok(call);
        const read = printed.subarray(call.readingStart, call.readingEnd).toString();
        const [, offset, index] = /^f\d+\(buffer, (x\d+)(?:, (x\d+))?\)$/.exec(read);
        const raw = full.subarray(call.start, call.end).toString();
        assert.equal((raw.match(/@gas\(/g) || []).length, body.startsWith("let ") ? 3 : 2);
        const at = text.indexOf(view === "text" ? raw : read);
        assert.ok(at >= 0);
        await inspectToken(page, code, "f" + def.id, at);
        assert.ok((await page.locator("#term-summary").textContent()).includes(label));
        const rule = await page.locator("#term-rule").textContent();
        assert.ok(rule.includes("从 buffer 的字节偏移 " + offset + " 开始"));
        if (index) assert.ok(rule.includes("检查索引 " + index));
        if (body.startsWith("let ")) {
          const [, flag, last] = /let \((x\d+), (x\d+)\) = $/.exec(text.slice(0, at));
          assert.ok(rule.includes(flag + " 表示长度非零，" + last + " 是长度减一"));
          assert.ok(rule.includes("按 256 位回绕"));
        }
        await page.keyboard.press("Escape");
        await page.evaluate(() => getSelection().removeAllRanges());
        assert.equal(await code.textContent(), text);
      }
    }
    async function checkOrderedFailures() {
      if (name !== "router02") return;
      const text = await code.textContent();
      const match = /\((\(cast<address>\(x\d+\) != 0\)) \|\| revert (f\d+)\(buffer, (\(cast<address>\(x\d+\) != cast<address>\(x\d+\)\))\)\)/.exec(text);
      assert.ok(match);
      const [, second, fn, first] = match;
      const at = text.indexOf(fn + "(buffer,", match.index);
      await inspectToken(page, code, fn, at);
      const notes = await page.locator("#term-rule").textContent();
      const early = 'ascii"UniswapV2Library: IDENTICAL_ADDRESSES"';
      const late = 'ascii"UniswapV2Library: ZERO_ADDRESS"';
      assert.ok(notes.includes(first) && notes.includes(second) && notes.includes(early) && notes.includes(late));
      assert.ok(notes.indexOf(first) < notes.indexOf(early) && notes.indexOf(early) < notes.indexOf(second) &&
        notes.indexOf(second) < notes.indexOf(late));
      assert.ok((await page.locator("#term-example").textContent()).includes("x1: bool ← " + first + " · 前置条件"));
      const raw = "revert " + fn + "(buffer, " + first + ")";
      const visible = Buffer.from(a.formal.reading), formal = Buffer.from(a.formal.text);
      const exits = a.mapping.filter(loc => loc.role === "statement" &&
        loc.start >= branch.start && loc.end <= branch.end &&
        a.formal.certificate.rows[loc.step].opcode === 0xfd &&
        visible.subarray(loc.readingStart, loc.readingEnd).toString() === raw);
      assert.equal(exits.length, 2);
      assert.deepEqual(exits.map(loc => a.formal.certificate.rows[loc.step].pc), [20006, 20202]);
      const firstExit = notes.indexOf("（REVERT · PC 20006）");
      const secondExit = notes.indexOf("（REVERT · PC 20202）");
      assert.ok(notes.indexOf(early) < firstExit && firstExit < notes.indexOf(second) && notes.indexOf(late) < secondExit);
      for (const loc of exits) assert.equal(formal.subarray(loc.start, loc.end).toString(), raw);
      await page.keyboard.press("Escape");
      await page.evaluate(() => getSelection().removeAllRanges());
      assert.equal(await code.textContent(), text);
    }
    await checkOrderedFailures();
    await checkWordAddress("reading");
    await checkBoundReads("reading");
    const value = code.locator(".role-value").first();
    const id = await value.getAttribute("data-occurrence");
    const mapped = a.mapping.find(row => row.id === id);
    assert.ok(mapped.origins.length && mapped.start >= branch.start && mapped.end <= branch.end);
    await value.press("Enter");
    const links = await page.locator("#origin-links").textContent();
    for (const o of mapped.origins) assert.ok(links.includes("HIR[" + o.hirIndex + "] · PC " + o.pc + " · "));
    await page.locator("#toggle-gas").click();
    assert.equal(await code.textContent(), excerpt(a.formal.text, branch.start, branch.end));
    assert.equal(await code.locator('.linked[data-occurrence="' + id + '"]').count(), 1);
    assert.equal(await download("#download-text"), a.formal.text);
    await checkOrderedFailures();
    await checkWordAddress("text");
    await checkBoundReads("text");
    if (name === "router02") {
      // Follow the cost at this call to its own JUMPI, even though other
      // callers share the same predicate text and the same function.
      const fee = code.locator(".role-resource").filter({hasText:/^branch\(x\d+, 1, 0\)$/});
      assert.equal(await fee.count(), 1);
      const step = Number((await fee.getAttribute("data-occurrence")).split(".")[0]) - 1;
      const test = a.mapping.find(m => m.id === step + ".statement");
      const def = a.formal.certificate.functions.find(f => f.body.start <= test.start && test.end <= f.body.end);
      assert.ok(def && def.calls.length > 1);
      const predicate = "(cast<address>(x0) < cast<address>(x1))";
      const target = code.locator(".linked");
      await fee.click();
      await page.locator("#occurrence-links .choice-link").click();
      assert.equal(await page.locator("#section-select").inputValue(), "f" + def.id);
      assert.equal(await target.textContent(), predicate);
      const displayed = await target.getAttribute("data-occurrence");
      const visible = a.mapping.find(m => m.id === displayed);
      assert.deepEqual([visible.start, visible.end], [test.start, test.end]);
      assert.ok((await page.locator("#selection-info").textContent()).includes(test.id));
      const evidence = JSON.parse(await page.locator("#evidence-data").textContent());
      assert.deepEqual(evidence.certificate, [{step, ...a.formal.certificate.rows[step]}]);
      await page.locator("#toggle-gas").click();
      assert.equal(await target.textContent(), predicate);
      await target.click();
      const shared = JSON.parse(await page.locator("#evidence-data").textContent());
      const uses = a.mapping.filter(m => m.role === test.role &&
        m.readingStart === test.readingStart && m.readingEnd === test.readingEnd);
      assert.ok(uses.length > 1);
      assert.deepEqual(new Set(shared.certificate.map(row => row.step)), new Set(uses.map(m => m.step)));
      await page.locator("#section-back").click();
      assert.equal(await page.locator("#section-select").inputValue(), "arm-" + index);
      assert.equal(await code.textContent(), reading);
      assert.equal(page.url(), url);
      await page.locator("#toggle-gas").click();
    }
    if (name === "weth9") {
      await writes(transfer);
      // The very same JUMPI has a charge here and a visible guard
      // when the other entry supplies the caller's source address.
      const inBranch = part => a.mapping.filter(m =>
        part.start <= m.start && m.end <= part.end && a.formal.certificate.rows[m.step].pc === 1810);
      const [fee] = inBranch(branch);
      const paid = code.locator('[data-occurrence="' + fee.id + '"]');
      assert.equal(fee.role, "resource");
      assert.equal(await paid.textContent(), "10");
      await paid.press("Enter");
      assert.match(await page.locator("#origin-links").textContent(), /PC 1810 /);
      assert.doesNotMatch(reading, /slot\.mapping\(4,/);
      const other = arms.findIndex(item => item.selector === "0x23b872dd");
      const [guard] = inBranch(arms[other].branch);
      assert.equal(guard.role, "statement");
      await page.locator("#section-select").selectOption("arm-" + other);
      assert.match(await code.textContent(), /slot\.mapping\(4,/);
      await writes([
        "映射 4[地址(参数字 0)][调用者] ← 该槽读值 x20 − 参数字 2",
        "映射 3[地址(参数字 0)] ← 该槽读值 x14 − 参数字 2",
        "映射 3[地址(参数字 1)] ← 该槽读值 x17 + 参数字 2"
      ]);
      await code.locator('[data-occurrence="' + guard.id + '"]').press("Enter");
      assert.match(await page.locator("#origin-links").textContent(), /PC 1810 /);
      await page.locator("#section-select").selectOption("arm-" + index);
    }
    await page.locator("#toggle-gas").click();
    assert.equal(await code.textContent(), reading);
    if (name === "weth9") {
      assert.equal(new URL(page.url()).searchParams.get("entry"), selector);
    } else {
      assert.equal(page.url(), url);
      // Visiting a different caller isn't a new entry selection. A policy
      // change must retain this position even while the URL points back.
      await page.locator("#close-source").click();
      const jump = page.locator("#section-jump"), scope = page.locator("#section-select");
      const helper = jump.locator("option").filter({hasText: /行 · f\d+ · 向前复制整字/}).first();
      await jump.selectOption(await helper.getAttribute("value"));
      const copy = await scope.inputValue();
      const other = jump.locator('optgroup[label="回到调用点"] option')
        .filter({hasText: / · 0x/, hasNotText: selector}).first();
      const choice = await other.getAttribute("value");
      const call = a.formal.certificate.functions.find(def => "f" + def.id === copy).calls[Number(choice)];
      const otherIndex = arms.findIndex(({branch}) => branch.start <= call.start && call.end <= branch.end);
      await jump.selectOption(choice);
      const caller = await scope.inputValue(), body = await code.textContent();
      assert.notEqual(caller, "arm-" + index);
      assert.equal(caller, "arm-" + otherIndex);
      assert.equal(page.url(), url);
      await checkCallAcrossGas(page, a.formal, call, arms[otherIndex].branch);
      const again = jump.locator("option").filter({hasText: "行 · " + copy + " ·"}).first();
      await jump.selectOption(await again.getAttribute("value"));
      assert.equal(await scope.inputValue(), copy);
      assert.equal(page.url(), url);
      await page.locator("#section-back").click();
      assert.equal(await scope.inputValue(), caller);
      assert.equal(page.url(), url);
      await checkCallAcrossGas(page, a.formal, call, arms[otherIndex].branch);
      await page.locator("#artifact-context").selectOption("unrestricted");
      await code.waitFor();
      assert.equal(await scope.inputValue(), caller);
      assert.equal(await code.textContent(), body);
      assert.equal(page.url(), url + "&context=unrestricted");
      await scope.selectOption("arm-0");
      assert.equal(new URL(page.url()).searchParams.get("entry"), arms[0].selector);
      await editLinkedExample(page, origin);
    }
  }
  assert.deepEqual(api, [origin + "/api/artifact", origin + "/api/artifact", origin + "/api/artifact?context=unrestricted"]);
  assert.equal(reads, 0);
  assert.deepEqual(errors, []);
});

test("entry selection preserves shared branches, history, gas policy and raw input privacy",
    {timeout: watchdog(30000)}, async t => {
  const shared = "0x5f3560e01c80631122334414601b57635566778814601d575f5ffd5b505b6004355f5260205ff3";
  const single = "0x5f3560e01c6312345678146011575f5ffd5b6004355f5260205ff3";
  let reads = 0;
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => { reads++; return single; });
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport: {width: 390, height: 844}});
  const code = page.locator("#formal-code"), scope = page.locator("#section-select");
  const errors = [], requests = [];
  page.on("pageerror", e => errors.push(e.message));
  page.on("request", r => { if (r.url().startsWith(origin + "/api/")) requests.push([r.url(), r.postData()]); });
  const url = origin + "/decompiler?source=" + shared + "&entry=0x55667788#test";
  await page.goto(url);
  await code.waitFor();
  assert.equal(await scope.inputValue(), "arm-1");
  assert.equal(await code.textContent(), "return pack_bytes<uint256>(abi.head(0))");
  assert.match(await page.locator("#section-context").textContent(), /共用分支/);
  assert.match(await code.getAttribute("aria-label"), /0x55667788（共用）/);
  const before = await page.evaluate(() => {
    history.replaceState({test: 1}, "", location.href);
    return history.length;
  });
  await scope.selectOption("arm-0");
  assert.equal(page.url(), url.replace("0x55667788#", "0x11223344#"));
  assert.equal(await page.locator("#abi-selector").inputValue(), "0x11223344");
  assert.deepEqual(await page.evaluate(() => [history.length, history.state]), [before, {test: 1}]);
  await page.locator("#section-back").click();
  assert.equal(page.url(), url);
  await page.locator("#section-all").click();
  assert.match(await code.textContent(), /0x11223344[\s\S]*0x55667788/);
  await page.locator("#section-back").click();
  assert.equal(await scope.inputValue(), "arm-1");
  assert.deepEqual(requests, [[origin + "/api/artifact", shared]]);
  await page.locator("#toggle-gas").click();
  await page.locator("#artifact-context").selectOption("unrestricted");
  await code.waitFor();
  assert.equal(await scope.inputValue(), "arm-1");
  assert.match(await code.textContent(), /@gas\(/);
  assert.equal(page.url(), url.replace("#", "&context=unrestricted#"));
  const pending = page.waitForResponse(origin + "/api/artifact");
  await page.goBack();
  await pending;
  await code.waitFor();
  assert.equal(await scope.inputValue(), "arm-1");
  assert.equal(page.url(), url);
  await page.locator("#raw-source").fill(single);
  await page.locator("#raw-lookup .submit").click();
  await code.waitFor();
  assert.equal(await scope.inputValue(), "all");
  await scope.selectOption("arm-0");
  assert.equal(page.url(), origin + "/decompiler#test");
  assert.equal(reads, 0);
  // A URL supplied by the reader may contain percent-encoded whitespace.
  // Selecting an arm must preserve every other field and the fragment.
  const supplied = origin + "/decompiler?tag=a~b&source=" + single.slice(0, 10) + "%20" + single.slice(10);
  await page.goto(supplied + "#note");
  await code.waitFor();
  assert.equal(await scope.inputValue(), "all");
  await scope.selectOption("arm-0");
  assert.equal(page.url(), supplied + "&entry=0x12345678#note");
  await page.reload();
  await code.waitFor();
  assert.equal(await scope.inputValue(), "arm-0");
  assert.equal(await code.textContent(), "return pack_bytes<uint256>(abi.head(0))");
  assert.equal(reads, 0);
  const addressUrl = origin + "/decompiler?address=" + weth;
  await page.goto(addressUrl);
  await page.locator("#inspect-address").click();
  await code.waitFor();
  await scope.selectOption("arm-0");
  assert.equal(page.url(), addressUrl);
  assert.equal(reads, 2);
  assert.deepEqual(errors, []);
});

test("entry links reject malformed, duplicate, ambiguous or unpaired locations without relabelling the default",
    {timeout: watchdog(30000)}, async t => {
  let reads = 0;
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => { reads++; return "0x"; });
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport: {width: 320, height: 568}});
  const code = page.locator("#formal-code"), notice = page.locator("#entry-notice");
  const errors = [];
  page.on("pageerror", e => errors.push(e.message));
  const source = "0x5f3560e01c80631122334414601c57806355667788146026575f5ffd5b6004355f5260205ff35b6024355f5260205ff3";
  const api = origin + "/api/artifact";
  async function fallback(input, value, edit) {
    if (edit) {
      const {artifact} = await (await fetch(api, {method: "POST", body: input})).json();
      edit(artifact.layouts);
      await page.route(api, route => route.fulfill({json: {analysisMs: 1, artifact}}), {times: 1});
    }
    const next = page.waitForResponse(api);
    await page.goto(origin + "/decompiler?source=" + input + "&entry=" + value);
    const {artifact} = await (await next).json();
    await notice.waitFor();
    assert.match(await notice.textContent(), /无法精确定位/);
    assert.equal(await code.textContent(), artifact.formal.reading);
    assert.equal(await code.getAttribute("aria-label"), "高级语言正文");
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
    await page.locator("#toggle-gas").click();
    assert.equal(await code.textContent(), artifact.formal.text);
    assert.ok(await notice.isVisible());
  }
  const key = "0x55667788";
  for (const bad of ["", "55667788", "0x5566778", "0x556677880", "0x5566778g", key + "%20",
    key + "&entry=" + key, key + "&source=" + source, "0xdeadbeef"])
    await fallback(source, bad);
  // A real second comparison with the same key selects a different argument.
  await fallback(source.replace("55667788", "11223344"), "0x11223344");
  await fallback(source, key, rows => { delete rows[1].branch; });
  await fallback(source, key, rows => { rows[1].branch.readingStart = rows[0].branch.readingStart; });
  await fallback(source, key, rows => { rows[1].branch.end++; });
  await fallback(source, key, rows => { rows.push({...rows[1], branch: null}); });
  await fallback(source, "0x12345678", rows => { rows[1].selector = "0x12345678"; });
  // A selector can be the first operand of a checked short-circuit
  // condition. Its selected arm starts before that comparison.
  const together = "0x365f3560e01c8063112233401460335780635566778814601d575f5ffd5b60208210156029575f5ffd5b6004355f5260205ff35b00";
  const opposed = "0x365f3560e01c80631122334014602d578063556677881415602f575b602082106033575b6004355f5260205ff35b005b5f5ffd5b5f5ffd";
  for (const input of [together, opposed]) {
    const next = page.waitForResponse(api);
    await page.goto(origin + "/decompiler?source=" + input + "&entry=" + key);
    const {artifact} = await (await next).json();
    await code.waitFor();
    const {branch, params, readingStart} = artifact.layouts[1];
    assert.ok(branch.readingStart < readingStart && params.length === 1);
    assert.equal(await page.locator("#section-select").inputValue(), "arm-1");
    assert.equal(await notice.isVisible(), false);
    const f = artifact.formal;
    assert.equal(await code.textContent(), excerpt(f.reading, branch.readingStart, branch.readingEnd));
    assert.match(await code.textContent(), input === together ? /^if !\(\(.* && / : /^if \(.* \|\| /);
    await page.locator("#toggle-gas").click();
    assert.equal(await code.textContent(), excerpt(f.text, branch.start, branch.end));
  }
  // Keep both projections aligned while corrupting the selected extent
  // or the word. The optional link must disappear in all three cases.
  await fallback(together, key, rows => {
    rows[1].branch.start += "@gas(3, 3, 3, 3, 10) ".length;
  });
  await fallback(together, key, rows => {
    rows[1].branch.end--; rows[1].branch.readingEnd--;
  });
  await fallback(together, key, rows => {
    Object.assign(rows[1].params[0], {word:1, offset:36});
  });
  await fallback("0x00", key);
  await page.goto(origin + "/decompiler?source=0xf1&entry=" + key);
  await notice.waitFor();
  assert.ok(await code.isHidden());
  assert.ok(await page.locator("#download-text").isDisabled());
  assert.match(await page.locator("#formal-error").textContent(), /PC 0/);
  assert.equal(reads, 0);
  assert.deepEqual(errors, []);
});

test("the direct two-register loop keeps the load, writes, guard and prices at their original PCs",
    {timeout:watchdog(30000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath:process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport:{width:390,height:800}});
  const errors = [];
  page.on("pageerror", e => errors.push(e.message));
  const source = "0x6000356080016037608036610023575b81548152906001019060200180831161000f575b50505000";
  const pending = page.waitForResponse(origin + "/api/artifact");
  await page.goto(origin + "/decompiler?source=" + source);
  const {artifact} = await (await pending).json();
  const code = page.locator("#formal-code");
  await code.waitFor();
  const {reading,text,certificate:{rows}} = artifact.formal;
  assert.match(reading,/if \(\(128 \+ x0\) > x11\) \{\s+x5 = x11;\s+x6 = x10;\s+continue\s+\} else \{\s+break \(x11, x10\)/);
  assert.match(text,/let x9 = @gas\(1, 3\) evm\.sload\(x6\);/);
  for (const gas of [false,true]) {
    if (gas) await page.locator("#toggle-gas").click();
    assert.equal(await code.textContent(), gas ? text : reading);
    for (const [pc,role,expected] of [
      [17, "value", "evm.sload(x6)"],
      [19, "statement", "buffer = overlay(buffer, x5, pack_bytes<uint256>(x9))"],
      [23, "value", "(1 + x6)"],
      [27, "value", "(32 + x5)"],
      [34, "statement", "((128 + x0) > x11)"],
      ...(gas ? [[16, "resource", "3"], [18, "resource", "3"]] : [])
    ]) {
      const hit = artifact.mapping.find(m => rows[m.step].pc === pc && m.role === role);
      const term = code.locator('[data-occurrence="' + hit.id + '"]');
      assert.equal(await term.textContent(), expected);
      await term.press("Enter");
      assert.equal(await page.locator('#physical-rows [data-pc="' + pc + '"].linked').count(), 1);
      await page.locator("#close-source").click();
    }
  }
  assert.deepEqual(errors, []);
});

test("word copies keep the cursor order, caller offset and only the live results",
    {timeout: watchdog(30000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser);
  const api = origin + "/api/artifact";
  const errors = [];
  page.on("pageerror", err => errors.push(err.message));
  const push = n => "61" + n.toString(16).padStart(4, "0");
  // One of the two pointers uses a reversed addition. Reading the
  // final source pointer in SSTORE forces the return tuple to survive.
  for (const live of [true, false]) {
    let src = "335f52";
    for (let i = 0; i < 9; ++i) {
      src += "3460105f3560209001";
      const at = src.length / 2;
      const rest = "5780518252602090019060200190916020900391" + push(at) + "56";
      src += "5b60208310" + push(at + 8 + rest.length / 2) + rest;
      src += live ? "5b5f555050" : "5b505050";
    }
    const pending = page.waitForResponse(api);
    await page.goto(origin + "/decompiler?source=0x" + src + "60405ff3");
    const {artifact} = await (await pending).json();
    const f = artifact.formal;
    const [def] = f.certificate.functions;
    assert.equal(def.calls.length, 9);
    assert.ok(f.reading.includes("mut (x4, x5, x6, x11) = (x1, x2, x3, x0);\n  while (x6 >= 32) {"));
    assert.ok(f.reading.includes("x4 = (x4 + 32);\n    x5 = (32 + x5);\n    x6 = (x6 - 32)"));
    assert.ok(f.reading.includes(live ? "  };\n  (x4, x5, x6, x11)\n}" : "  };\n  x11\n}"));
    const select = page.locator("#section-select"), code = page.locator("#formal-code");
    await code.waitFor();
    const label = await select.locator("#section-f0").textContent();
    assert.ok(label.includes(live ? "返回两个游标" : "返回更新后的缓冲区"));
    assert.ok(f.reading.includes((live ? "= " : "buffer = ") + "f0(buffer, (x2 + 32), 16, x1)"));
    assert.equal(f.reading.includes("evm.sstore(0, x4)"), live);
    const reading = Buffer.from(f.reading);
    const call = def.calls.find(use => reading.subarray(use.readingStart, use.readingEnd).toString() ===
      "f0(buffer, (x2 + 32), 16, x1)");
    assert.ok(call);
    for (const [view, start] of [["reading", call.readingStart], ["text", call.start]]) {
      if (view === "text") await page.locator("#toggle-gas").click();
      assert.equal(await code.textContent(), f[view]);
      await inspectToken(page, code, "f0", Buffer.from(f[view]).subarray(0, start).toString().length);
      assert.match(await page.locator("#term-rule").textContent(), /三个寄存器的更新和回跳费用一起列在 x4 的更新前/);
      assert.equal(await page.locator("#term-example").textContent(),
        "x0: bytes ← buffer\nx1: uint256 ← (x2 + 32) · 源偏移\nx2: uint256 ← 16 · 目标偏移\nx3: uint256 ← x1 · 字节数");
      await page.keyboard.press("Escape");
      await page.evaluate(() => getSelection().removeAllRanges());
    }
    if (!live) {
      const jump = page.locator("#section-jump");
      const calls = jump.locator("option").filter({hasText:"行 · f0 ·"});
      assert.equal(await calls.count(), 9);
      await jump.selectOption(await calls.last().getAttribute("value"));
      assert.equal(await select.inputValue(), "f0");
      await page.locator("#section-back").click();
      await checkCallAcrossGas(page, f, def.calls[8], undefined, true);
      // Leave every byte and charge intact, but exchange the two ADD
      // value links. Both projections must reject the false association.
      const wrong = structuredClone(artifact);
      const moved = wrong.mapping.filter(m => m.role === "value" &&
        def.body.start <= m.start && m.end <= def.body.end && wrong.formal.certificate.rows[m.step].opcode === 1);
      assert.equal(moved.length, 18);
      const [srcAdd, dstAdd] = moved;
      for (const k of ["start", "end", "readingStart", "readingEnd"]) {
        [srcAdd[k], dstAdd[k]] = [dstAdd[k], srcAdd[k]];
      }
      await page.route(api, route => route.fulfill({json:{analysisMs:1, artifact:wrong}}), {times:1});
      await page.reload();
      await page.locator("#artifact-progress").filter({hasText:"循环位置与证书行不一致"}).waitFor();
      assert.ok(await page.locator("#artifact-result").isHidden());
      // The load must use the current image slot.
      const corrupt = structuredClone(artifact);
      for (const k of ["reading", "text"]) {
        assert.ok(corrupt.formal[k].includes("slice_zero_padded(x11, x4, 32)"));
        corrupt.formal[k] = corrupt.formal[k].replace("slice_zero_padded(x11, x4, 32)", "slice_zero_padded(x10, x4, 32)");
      }
      await page.route(api, route => route.fulfill({json:{analysisMs:1, artifact:corrupt}}), {times:1});
      await page.reload();
      await page.locator("#artifact-progress").filter({hasText:"函数声明、调用位置与正文不一致"}).waitFor();
      assert.ok(await page.locator("#artifact-result").isHidden());
      for (const k of ["reading", "text"]) {
        assert.ok(f[k].includes("(x4 + 32)"));
        f[k] = f[k].replace("(x4 + 32)", "(x4 + 31)");
      }
      await page.route(api, route => route.fulfill({json:{analysisMs:1,artifact}}), {times:1});
      await page.reload();
      await page.locator("#artifact-progress").filter({hasText:"函数声明、调用位置与正文不一致"}).waitFor();
      assert.ok(await page.locator("#artifact-result").isHidden());
    }
  }
  assert.deepEqual(errors, []);
});

test("a touch on a helper offers the arguments and the precise declaration jump",
    {timeout: watchdog(30000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath:process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport:{width:390,height:844}, hasTouch:true});
  const code = page.locator("#formal-code"), scope = page.locator("#section-select");
  const errors = [];
  page.on("pageerror", e => errors.push(e.message));
  const url = origin + "/decompiler?example=weth9&entry=0x06fdde03";
  await page.goto(url);
  await code.waitFor();
  const current = await scope.inputValue(), body = await code.textContent();
  const point = await termPoint(code, "f0");
  await code.evaluate((pane, y) => {
    pane.scrollTop += y - pane.getBoundingClientRect().top - pane.clientHeight / 3;
  }, point.y);
  const tap = await termPoint(code, "f0");
  await page.touchscreen.tap(tap.x, tap.y);
  await page.locator("#term-card").waitFor({timeout:watchdog(2500)});
  assert.equal(await scope.inputValue(), current);
  assert.match(await page.locator("#term-example").textContent(), /x1: uint256 ← x5\nx2: uint256 ← x18/);
  await page.getByRole("button", {name:"跟踪引用 x18", exact:true}).tap();
  assert.match(await page.locator("#term-example").textContent(), /let x18 = \(32 \+ x16\)/);
  await page.getByRole("button", {name:"回到上一层 f0", exact:true}).tap();
  await page.getByRole("button", {name:"查看函数定义", exact:true}).tap();
  assert.equal(await scope.inputValue(), "f0");
  assert.ok(await page.locator("#term-card").isHidden());
  await page.locator("#section-back").tap();
  assert.equal(await page.evaluate(() => CSS.highlights.get("section-target").values().next().value.toString()),
    "f0(buffer, x5, x18)");
  assert.equal(await code.textContent(), body);
  assert.equal(page.url(), url);
  assert.deepEqual(errors, []);
});

test("a shared indexed loop shows both physical loads, caller arguments and the current image",
    {timeout: watchdog(30000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser);
  const errors = [];
  page.on("pageerror", err => errors.push(err.message));
  const source = "0x" + (await readFile(core + fixture, "utf8")).trim();
  const api = origin + "/api/artifact";
  const pending = page.waitForResponse(api);
  await page.goto(origin + "/decompiler?source=" + source);
  const {artifact} = await (await pending).json();
  const code = page.locator("#formal-code"), scope = page.locator("#section-select");
  await code.waitFor();
  const f = artifact.formal;
  const def = f.certificate.functions.find(d =>
    f.reading.slice(d.body.readingStart, d.body.readingEnd).startsWith("mut (x4, x3) = (x0, 0);\n  while (x3 < x1) {"));
  assert.equal(def.calls.length, 2);
  const name = "f" + def.id;
  assert.match(await scope.locator("#section-" + name).textContent(), /循环更新缓冲区.*返回缓冲区.*2 处调用/);
  const entries = artifact.layouts.filter(l => l.branch);
  const index = entries.findIndex(l => l.selector === "0x06fdde03");
  await scope.selectOption("arm-" + index);
  const view = await code.textContent();
  assert.ok(view.includes("buffer = " + name + "(buffer,"));
  // The entries are separate spans inside this one grouped expression.
  const store = "abi.packed_store<uint256, uint256>";
  for (const paid of [false, true]) {
    if (paid) await page.locator("#toggle-gas").click();
    const body = await code.textContent();
    const offset = body.indexOf(store + "(buffer, 64, x8, 96, x5)");
    assert.ok(offset >= 0);
    await inspectToken(page, code, store, offset);
    assert.equal(await page.locator("#term-sample-label").textContent(), "本次写入顺序");
    assert.equal(await page.locator("#term-example").textContent(),
      "原缓冲区 buffer\n0 · uint256 · 偏移 64 ← x8\n1 · uint256 · 偏移 96 ← x5");
    await page.getByRole("button", {name:"跟踪引用 x5", exact:true}).click();
    assert.match(await page.locator("#term-example").textContent(), /storage\.bytes_length\(/);
    await page.getByRole("button", {name:"回到上一层 " + store, exact:true}).click();
    assert.equal(await page.locator("#term-sample-label").textContent(), "本次写入顺序");
    await page.keyboard.press("Escape");
    await page.evaluate(() => getSelection().removeAllRanges());
    assert.equal(await code.textContent(), body);
  }
  await page.locator("#toggle-gas").click();
  assert.equal(await code.textContent(), view);
  const at = view.indexOf(name + "(buffer,");
  assert.ok(at > 0);
  await inspectToken(page, code, name, at);
  assert.match(await page.locator("#term-rule").textContent(), /每轮先检查 while 条件.*先更新索引 x3，再写回缓冲区 x4/);
  assert.equal(await page.locator("#term-example").textContent(),
    "x0: bytes ← buffer\nx1: uint256 ← x5\nx2: uint256 ← x18");
  await page.getByRole("button", {name:"跟踪引用 x5", exact:true}).click();
  assert.match(await page.locator("#term-example").textContent(),
    /let x5 = storage\.bytes_length\(evm\.sload\(0\)\);/);
  await page.getByRole("button", {name:"回到上一层 " + name, exact:true}).click();
  await page.getByRole("button", {name:"跟踪引用 x18", exact:true}).click();
  assert.match(await page.locator("#term-example").textContent(), /let x18 = \(32 \+ x16\)/);
  await page.keyboard.press("Escape");
  await page.evaluate(() => getSelection().removeAllRanges());
  const jump = page.locator("#section-jump");
  const target = jump.locator("option").filter({hasText:"循环更新缓冲区"}).first();
  await jump.selectOption(await target.getAttribute("value"));
  assert.equal(await scope.inputValue(), name);
  const shared = await code.textContent();
  assert.ok(shared.includes("x3 = (x3 + 32);\n    x4 = x8\n  };\n  x4"));
  assert.doesNotMatch(shared, /(?:continue|break|loop ->)/);
  const load = code.locator(".role-value").filter({hasText:"slice_zero_padded(x4, (128 + x3),"}).last();
  await load.press("Enter");
  const links = page.locator("#origin-links").getByRole("button");
  assert.equal(await links.count(), 2);
  for (const pc of [253, 806]) assert.equal(await links.filter({hasText:"PC " + pc + " "}).count(), 1);
  await page.locator("#close-source").click();
  await page.locator("#toggle-gas").click();
  const paid = await code.textContent();
  assert.match(paid, /while @gas\(1, 3, 3, 3, 3, 3, 10\) \(x3 < x1\) \{/);
  assert.match(paid, /memory\(3, x5, 32, 0\).*slice_zero_padded\(x4,/);
  assert.match(paid, /memory\(3, x7, 32, 0\).*overlay\(x4,/);
  assert.match(paid, /x3 = @gas\(3, 3, 3, 3, 2, 3, 8\) \(x3 \+ 32\);/);
  await page.locator("#section-back").click();
  assert.equal(await page.evaluate(() => CSS.highlights.get("section-target").values().next().value.toString()),
    f.text.slice(def.calls[0].start, def.calls[0].end));
  const arm = entries[index].branch;
  const call = def.calls.find(use => arm.start <= use.start && use.end <= arm.end);
  assert.ok(call);
  await checkCallAcrossGas(page, f, call, arm, true);
  await page.locator("#toggle-gas").click();
  assert.equal(await code.textContent(), view);
  // Filtering a prior selection while the function is out of view
  // must recover all PCs sharing the expression, even before it is painted.
  await jump.selectOption(await target.getAttribute("value"));
  await load.press("Enter");
  const filter = page.locator("#origin-filter");
  await filter.selectOption("resource");
  assert.equal(await links.count(), 0);
  await page.locator("#close-source").click();
  await page.locator("#section-back").click();
  assert.equal(await code.textContent(), view);
  await page.locator("#toggle-source").click();
  await filter.selectOption("all");
  assert.equal(await links.count(), 2);
  for (const pc of [253, 806]) assert.equal(await links.filter({hasText:"PC " + pc + " "}).count(), 1);
  await page.locator("#close-source").click();
  // A leading zero in a variable is not valid dictionary syntax. Keep
  // the same lengths in both views so that span bounds alone cannot catch it.
  const renamed = {...f};
  for (const [key, start, end] of [["text", call.start, call.end],
      ["reading", call.readingStart, call.readingEnd]]) {
    const bytes = Buffer.from(f[key]), before = bytes.subarray(start, end).toString();
    assert.ok(before.endsWith("x18)"));
    bytes.write("x08", end - 4);
    renamed[key] = bytes.toString();
  }
  await page.route(api, route => route.fulfill({json:{analysisMs:1, artifact:{...artifact, formal:renamed}}}), {times:1});
  await page.reload();
  await page.locator("#artifact-progress").filter({hasText:"函数声明、调用位置与正文不一致"}).waitFor();
  assert.ok(await page.locator("#artifact-result").isHidden());
  // Keep the byte positions and both projections aligned. A word or
  // an address cannot be written back as the current image.
  const reject = async (alter, conflict = "函数声明、调用位置与正文不一致") => {
    const bad = structuredClone(artifact);
    alter(bad);
    await page.route(api, route => route.fulfill({json:{analysisMs:1, artifact:bad}}), {times:1});
    await page.reload();
    await page.locator("#artifact-progress").filter({hasText:conflict}).waitFor();
    assert.ok(await page.locator("#artifact-result").isHidden());
  };
  for (const bad of ["x5", "x6", "x0"]) {
    await reject(({formal}) => {
      for (const key of ["text", "reading"]) {
        assert.ok(formal[key].includes("x4 = x8\n"));
        formal[key] = formal[key].replace("x4 = x8\n", "x4 = " + bad + "\n");
      }
    });
  }
  await reject(({formal}) => {
    formal.text = formal.text.replace("memory(3, x5, 32, 0)", "memory(3, x7, 32, 0)");
  });
  await reject(({formal}) => {
    formal.text = formal.text.replace("x3 = @gas(3, 3, 3, 3, 2, 3, 8)", "x3 = @gas(3, 3, 3, 3, 2, 3, 9)");
  });
  await reject(({mapping}) => {
    const step = mapping.find(m => m.role === "statement" && m.start >= def.body.start &&
      m.end <= def.body.end && f.certificate.rows[m.step].opcode === 0x57);
    step.readingEnd--;
    step.end--;
  }, "循环位置与证书行不一致");
  assert.deepEqual(errors, []);
});

test("WETH keeps a full-width reader, mapped selection and source drawer across fullscreen changes",
    {timeout: watchdog(45000)}, async t => {
  const source = "0x" + (await readFile(core + fixture, "utf8")).trim();
  const port = await startWorkbench(t, account => account === weth ? source : "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport: {width: 1440, height: 900}});
  await page.goto("http://127.0.0.1:" + port + "/decompiler?address=" + weth);
  await page.locator("#inspect-address").click();
  const code = page.locator("#formal-code");
  const toggle = page.locator("#toggle-fullscreen");
  const drawer = page.locator("#source-panel");
  const close = page.locator("#close-source");
  await code.waitFor();
  const reading = await code.textContent();
  const word = code.locator(".role-value").filter({hasText: "evm.sload("}).last();
  for (const [width, height] of [[1440, 900], [390, 844], [320, 568]]) {
    await page.setViewportSize({width, height});
    const panel = await code.boundingBox();
    assert.ok(await drawer.isHidden());
    assert.ok(panel.width >= width * 0.98);
    assert.ok(panel.height >= height * 0.73);
    assert.equal(await code.evaluate(el => getComputedStyle(el).whiteSpace), "pre");
    await word.click();
    assert.ok(await drawer.isVisible());
    const pane = await code.boundingBox(), details = await drawer.boundingBox();
    assert.equal(pane.width, panel.width);
    assert.ok(pane.y + pane.height <= details.y + 1);
    assert.ok((await close.boundingBox()).x < width);
    const sourceRows = await page.locator("#physical-rows .linked").count();
    assert.ok(sourceRows > 0);
    await close.click();
    const before = await code.evaluate(el => ({top: el.scrollTop, left: el.scrollLeft}));
    assert.ok(before.top > 0);
    await toggle.click();
    const full = await code.boundingBox();
    assert.ok(full.width >= width * 0.98 && full.height >= height * 0.9);
    assert.equal(await code.textContent(), reading);
    assert.ok(await word.evaluate(e => e.classList.contains("linked")));
    await code.press("Alt+j");
    assert.ok(await drawer.isVisible());
    assert.equal(await page.locator("#physical-rows .linked").count(), sourceRows);
    await page.keyboard.press("Escape");
    assert.ok(await drawer.isHidden());
    assert.ok(await page.locator("#formal-fullscreen").isVisible());
    if (width === 390) await toggle.click();
    else await page.keyboard.press("Escape");
    assert.ok(await page.locator("#formal-fullscreen").isHidden());
    assert.ok(await toggle.evaluate(e => document.activeElement === e));
    assert.ok(Math.abs(await code.evaluate(el => el.scrollTop) - before.top) < 50);
    assert.ok(Math.abs(await code.evaluate(el => el.scrollLeft) - before.left) < 5);
    assert.equal(await page.locator("#physical-rows .linked").count(), sourceRows);
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
  }
  await toggle.click();
  await page.locator("#toggle-gas").click();
  assert.match(await code.textContent(), /^evm-lang osaka message evm64\n/);
  await page.keyboard.press("Escape");
  assert.ok(await word.evaluate(e => e.classList.contains("linked")));
});

test("horizontal panning, wrap and source navigation remain independent on a narrow screen",
    {timeout: watchdog(25000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport: {width: 320, height: 568}, hasTouch: true});
  const code = page.locator("#formal-code"), wrap = page.locator("#toggle-wrap");
  const drawer = page.locator("#source-panel");
  await page.goto(origin + "/decompiler?source=0x346040526002605efd");
  await code.waitFor();
  const reading = await code.textContent();
  const scrollLeft = await code.evaluate(el => {
    el.scrollLeft = el.scrollWidth;
    return el.scrollLeft;
  });
  assert.ok(scrollLeft > 0);
  await wrap.tap();
  assert.equal(await wrap.getAttribute("aria-pressed"), "true");
  assert.ok(await code.evaluate(el => el.scrollWidth === el.clientWidth));
  assert.equal(await code.textContent(), reading);
  await code.press("Alt+z");
  assert.equal(await wrap.getAttribute("aria-pressed"), "false");
  assert.equal(await code.evaluate(el => el.scrollLeft), scrollLeft);

  await page.locator("#toggle-source").tap();
  assert.ok(await drawer.isVisible());
  await page.locator('[data-pc="0"] .asm-link').click();
  const value = code.locator(".role-value.linked").first();
  assert.ok(await value.evaluate(el => {
    const box = el.getBoundingClientRect(), pane = el.closest("pre").getBoundingClientRect();
    return box.left >= pane.left && box.right <= pane.right && box.bottom <= pane.bottom;
  }));
  await page.locator("#close-source").tap();
  assert.ok(await drawer.isHidden());
  assert.equal(await code.textContent(), reading);
  await code.press("Alt+j");
  assert.ok(await page.locator("#close-source").evaluate(el => document.activeElement === el));
  await page.keyboard.press("Escape");
  assert.ok(await drawer.isHidden());
  assert.ok(await page.locator("#toggle-source").evaluate(el => document.activeElement === el));
  await page.locator("#edit-input").click();
  assert.ok(await page.locator("#raw-source").evaluate(el => el === document.activeElement));
});

// Hit actual glyphs, including words sharing a single mapped text node.
// Give F2 an exact token range, even when a price or a mapped value
// splits the surrounding call into several text nodes.
async function inspectToken(page, code, name, at) {
  await code.evaluate((pane, {name, at}) => {
    const nodes = document.createTreeWalker(pane, NodeFilter.SHOW_TEXT);
    let start = at;
    while (nodes.nextNode()) {
      const node = nodes.currentNode;
      if (start >= node.length) { start -= node.length; continue; }
      if (!node.data.startsWith(name, start)) throw new Error("wrong token at " + at);
      pane.focus();
      const range = new Range();
      range.setStart(node, start);
      range.setEnd(node, start + name.length);
      const selection = getSelection();
      selection.removeAllRanges();
      selection.addRange(range);
      return;
    }
    throw new Error("missing token at " + at);
  }, {name, at});
  await page.keyboard.press("F2");
  await page.locator("#term-card").waitFor({timeout:watchdog(2500)});
}

async function termPoint(code, word) {
  return code.evaluate((pane, text) => {
    const walker = document.createTreeWalker(pane, NodeFilter.SHOW_TEXT);
    while (walker.nextNode()) {
      const node = walker.currentNode;
      const start = node.data.indexOf(text);
      if (start < 0) continue;
      const range = new Range();
      range.setStart(node, start);
      range.setEnd(node, start + text.length);
      const rect = range.getClientRects()[0];
      return {x: rect.left + rect.width / 2, y: rect.top + rect.height / 2};
    }
    throw new Error("missing text: " + text);
  }, word);
}

async function checkRepeatedTypeHelp(page, count) {
  const signature = page.locator("#term-signature");
  await signature.filter({hasText:"uint256*" + count}).waitFor({timeout:watchdog(2500)});
  await page.keyboard.press("F2");
  assert.ok(await page.locator("#term-card").evaluate(card => document.activeElement === card));
  assert.equal(await signature.textContent(), "uint256*" + count);
  assert.equal(await page.locator("#term-summary").textContent(), "连续 " + count + " 个结果的类型都是 uint256。");
  assert.match(await page.locator("#term-rule").textContent(), /函数或循环.*重复次数/);
}

test("local references reveal scoped declarations without changing either projection",
    {timeout: watchdog(35000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport: {width: 1220, height: 820}, hasTouch: true});
  const errors = [];
  page.on("pageerror", err => errors.push(err.message));
  const code = page.locator("#formal-code"), card = page.locator("#term-card");
  const jump = page.locator("#term-jump"), excerpt = page.locator("#term-example");
  // CALLDATASIZE now sits inside its comparison. There is no x0 to jump to.
  const direct = page.waitForResponse(origin + "/api/artifact");
  await page.goto(origin + "/decompiler?source=0x36600a573380015f55005b3480015f5500");
  await code.waitFor();
  const first = (await (await direct).json()).artifact.formal;
  assert.equal(await code.textContent(), first.reading);
  assert.match(first.text, /if \(evm\.calldatasize\(\) != @gas\(3, 10\) 0\)/);
  assert.doesNotMatch(first.text, /\bx0\b/);

  // CALLDATALOAD still has a charged @inline binding. Each arm also
  // defines its own x1, with the same two uses as in the direct form.
  const pending = page.waitForResponse(origin + "/api/artifact");
  await page.goto(origin + "/decompiler?source=0x5f35600b573380015f55005b3480015f5500");
  await code.waitFor();
  const {formal} = (await (await pending).json()).artifact;
  assert.equal(formal.reading, first.reading.replace("evm.calldatasize()", "evm.calldataload(0)"));

  // The range can lie inside a binding, a mapped value, or the unmapped
  // punctuation surrounding it. Use the same point as an actual reader.
  const point = (word, index, keyboard = false) => code.evaluate((el, {word, index, keyboard}) => {
    const walker = document.createTreeWalker(el, NodeFilter.SHOW_TEXT);
    let seen = 0;
    while (walker.nextNode()) {
      const node = walker.currentNode;
      for (const match of node.data.matchAll(/\bx\d+\b/g)) {
        if (match[0] !== word || seen++ !== index) continue;
        const range = new Range();
        range.setStart(node, match.index);
        range.setEnd(node, match.index + word.length);
        if (keyboard) {
          el.focus();
          const selection = getSelection();
          selection.removeAllRanges();
          selection.addRange(range);
        }
        const rect = range.getClientRects()[0];
        return {x: rect.left + rect.width / 2, y: rect.top + rect.height / 2};
      }
    }
    throw new Error("missing local " + word + " at " + index);
  }, {word, index, keyboard});
  const hover = async (word, index, expected) => {
    if (await card.isVisible()) await page.keyboard.press("Escape");
    const hit = await point(word, index);
    await page.mouse.move(hit.x, hit.y);
    await excerpt.filter({hasText: expected}).waitFor({timeout: watchdog(2500)});
  };
  const highlighted = () => code.evaluate(el => {
    const range = CSS.highlights.get("lang-term")?.values().next().value;
    const before = new Range();
    before.selectNodeContents(el);
    before.setEnd(range.startContainer, range.startOffset);
    return [before.toString().length, range.toString()];
  });
  const related = () => code.evaluate(el => [...(CSS.highlights.get("lang-refs") ?? [])].map(range => {
    const prefix = new Range();
    prefix.selectNodeContents(el);
    prefix.setEnd(range.startContainer, range.startOffset);
    return [prefix.toString().length, range.toString()];
  }));
  const all = (text, term) => [...text.matchAll(new RegExp(term, "g"))].map(m => [m.index, m[0]]);
  const initial = await code.innerHTML();
  await hover("x1", 2, /evm\.callvalue/);
  assert.equal(await page.locator("#term-signature").textContent(), "x1 · 第 2 行");
  assert.ok(await page.locator("#term-source").isVisible());
  assert.deepEqual(await related(), all(formal.reading, "x1").slice(0, 3));
  assert.match(await page.locator("#term-summary").textContent(), /另有 2 处/);
  const use = await highlighted();
  await jump.click();
  assert.deepEqual(await highlighted(), [formal.reading.indexOf("x1"), "x1"]);
  assert.equal(await jump.textContent(), "回到引用");
  await jump.click();
  assert.deepEqual(await highlighted(), use);
  assert.deepEqual(await related(), all(formal.reading, "x1").slice(0, 3));
  await page.keyboard.press("Escape");
  assert.deepEqual(await related(), []);
  await point("x1", 5, true);
  await page.keyboard.press("F2");
  await excerpt.filter({hasText: /evm\.caller/}).waitFor({timeout: watchdog(2500)});
  assert.equal(await page.locator("#term-signature").textContent(), "x1 · 第 6 行");
  assert.deepEqual(await related(), all(formal.reading, "x1").slice(3));
  await page.keyboard.press("Escape");
  await page.evaluate(() => getSelection().removeAllRanges());
  assert.equal(await code.innerHTML(), initial);
  await page.locator("#toggle-gas").click();
  assert.equal(await code.textContent(), formal.text);
  assert.doesNotMatch(formal.text, /\bx2\b/);
  await hover("x0", 1, /^@inline x0/);
  assert.deepEqual(await related(), all(formal.text, "x0"));
  assert.match(await page.locator("#term-summary").textContent(), /内联/);
  await page.keyboard.press("Escape");
  await page.locator("#toggle-gas").click();
  const tap = await point("x1", 5);
  await page.touchscreen.tap(tap.x, tap.y);
  await excerpt.filter({hasText: /evm\.caller/}).waitFor({timeout: watchdog(2500)});
  assert.equal(await code.textContent(), formal.reading);
  await page.keyboard.press("Escape");
  // A DOM-only fixture covers a shadowing initializer and a range binder.
  await code.evaluate(el => {
    el.textContent = 'let x4 = 10;\nlet x4 = {\n  let x9 = ascii"let x4 = 90; {";\n  x4\n};\n' +
      'mut (x6..x8) = (1, 2, 3);\n(x7, x4)';
  });
  const numbered = all(await code.textContent(), "x4");
  await hover("x4", 3, /^let x4 = 10/);
  assert.deepEqual(await related(), [numbered[0], numbered[3]]);
  await hover("x4", 4, /^let x4 = \{/);
  assert.deepEqual(await related(), [numbered[1], numbered[4]]);
  await hover("x7", 0, /^mut \(x6\.\.x8\)/);
  assert.deepEqual((await related()).map(p => p[1]), ["x6..x8", "x7"]);
  assert.match(await page.locator("#term-summary").textContent(), /第 2 个结果/);
  assert.match(await page.locator("#term-rule").textContent(), /初始绑定/);
  await jump.click();
  assert.equal((await highlighted())[1], "x6..x8");
  await page.keyboard.press("Escape");
  await hover("x4", 0, /^let x4 = 10/);
  await page.keyboard.press("Escape");
  const quoted = await point("x4", 2);
  await page.mouse.move(quoted.x, quoted.y);
  await page.waitForTimeout(250);
  assert.ok(await card.isHidden());
  // An unsupported binder has no declaration link. F2 should still
  // explain the selected identifier, never the first unrelated token.
  const unsupported = 'let x1 = 0;\nfor x2 in 0..<3 {\n  x2\n}';
  await code.evaluate((el, value) => { el.textContent = value; }, unsupported);
  await inspectToken(page, code, "x2", unsupported.lastIndexOf("x2"));
  assert.equal(await page.locator("#term-signature").textContent(), "x2");
  assert.ok(await jump.isHidden());
  await page.keyboard.press("Escape");
  await code.evaluate(el => {
    el.textContent = 'let x4 = ascii"x4";';
    el.focus();
    const i = el.textContent.lastIndexOf("x4");
    getSelection().setBaseAndExtent(el.firstChild, i, el.firstChild, i + 2);
  });
  await page.keyboard.press("F2");
  assert.ok(await card.isHidden());
  // A nested comma or an apparent identifier in a literal cannot
  // change the argument order or create another lexical link.
  const fields = "abi.packed_store<uint256, bytes4>";
  const words = fields + '(buffer, (32 + x0), pack_bits<uint128, uint128>(x1, x2), 64, evm.keccak256(ascii"x3, )"))';
  await code.evaluate((el, source) => { el.textContent = source; }, words);
  await inspectToken(page, code, fields, 0);
  assert.equal(await excerpt.textContent(),
    '原缓冲区 buffer\n0 · uint256 · 偏移 (32 + x0) ← pack_bits<uint128, uint128>(x1, x2)\n1 · bytes4 · 偏移 64 ← evm.keccak256(ascii"x3, )")');
  assert.deepEqual(await page.locator("#term-inputs button").allTextContents(), ["x0","x1","x2"]);
  await page.keyboard.press("Escape");
  await code.evaluate((el, s) => { el.textContent = s; }, fields + "(buffer, 0, x1)");
  await inspectToken(page, code, fields, 0);
  assert.equal(await page.locator("#term-sample-label").textContent(), "示例");
  assert.equal(await page.locator("#term-inputs button").count(), 0);
  assert.deepEqual(errors, []);
});

test("language help follows exact tokens across reading, metered, fullscreen and touch views",
    {timeout: watchdog(45000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport: {width: 1220, height: 820}, hasTouch: true,
    permissions: ["clipboard-read", "clipboard-write"]});
  const errors = [];
  page.on("pageerror", err => errors.push(err.message));
  const code = page.locator("#formal-code"), card = page.locator("#term-card");
  const gas = page.locator("#toggle-gas"), full = page.locator("#toggle-fullscreen");
  const signature = page.locator("#term-signature");
  const open = async source => {
    const pending = page.waitForResponse(origin + "/api/artifact");
    await page.goto(origin + "/decompiler?source=" + source);
    await code.waitFor();
    return (await (await pending).json()).artifact;
  };
  const hover = async (word, expected) => {
    const {x, y} = await termPoint(code, word);
    await page.mouse.move(x, y);
    await signature.filter({hasText: expected}).waitFor({timeout: watchdog(2500)});
    assert.ok((await page.locator("#term-summary").textContent()).length > 0);
    assert.ok((await page.locator("#term-rule").textContent()).length > 0);
    assert.ok((await page.locator("#term-example").textContent()).length > 0);
  };
  const bytes = "0x345f52601f5f60015e60205ff3";
  const artifact = await open(bytes);
  const initial = await code.innerHTML();
  await hover("overlay", /^overlay\(/);
  assert.match(await page.locator("#term-example").textContent(), /hex"11ff33"/);
  const source = page.locator("#term-source");
  const [file, line] = (await source.getAttribute("href")).split("#L");
  assert.equal(file, "https://github.com/evm-abstract-lab/lean-evm-lang/blob/" +
    artifact.versions.language + "/EvmLang/Values.lean");
  const definitions = await readFile(root + ".lake/packages/lean_evm_lang/EvmLang/Values.lean", "utf8");
  assert.match(definitions.split("\n")[Number(line) - 1], /"overlay"/);
  await source.hover();
  assert.ok(await card.isVisible());
  await hover("uint256", /^pack_bytes<uint256>/);
  assert.match(await page.locator("#term-rule").textContent(), /大端/);
  assert.equal(await code.innerHTML(), initial);
  const blank = await termPoint(code, ", 0, ");
  await page.mouse.move(blank.x, blank.y);
  await card.waitFor({state: "hidden", timeout: watchdog(2500)});
  assert.equal(await page.locator("#origin-links button").count(), 0);

  // Both calls belong to one mapped value inside a larger statement.
  const nested = await open("0x346040526002605efd");
  await hover("slice_zero_padded", /^slice_zero_padded\(/);
  assert.match(await page.locator("#term-example").textContent(), /hex"bb0000"/);
  await hover("pack_bytes", /^pack_bytes<uint256>/);
  await page.mouse.down();
  await page.mouse.up();
  const value = code.locator(".role-statement .role-value").filter({hasText: /^slice_zero_padded/}).first();
  assert.ok(await value.evaluate(el => el.classList.contains("linked")));
  assert.ok(await page.locator("#origin-links button").count() > 0);
  await value.press("F2");
  assert.match(await signature.textContent(), /^slice_zero_padded/);
  await page.keyboard.press("ArrowRight");
  assert.match(await signature.textContent(), /^pack_bytes<uint256>/);
  await page.keyboard.press("Escape");
  assert.ok(await card.isHidden());
  assert.ok(await value.evaluate(el => document.activeElement === el));
  await value.press("Enter");
  const from = await termPoint(code, "revert"), to = await termPoint(code, "uint256");
  await page.mouse.move(from.x, from.y);
  await page.mouse.down();
  await page.mouse.move(to.x, to.y, {steps: 6});
  await page.mouse.up();
  const selected = await page.evaluate(() => window.getSelection().toString());
  assert.match(selected, /slice_zero_padded\(pack_bytes/);
  await page.keyboard.press("Control+c");
  assert.equal(await page.evaluate(() => navigator.clipboard.readText()), selected);
  assert.ok(await value.evaluate(el => el.classList.contains("linked")));
  await page.evaluate(() => window.getSelection().removeAllRanges());

  await hover("revert", /^revert/);
  await full.click();
  assert.ok(await card.isHidden());
  await hover("uint256", /^pack_bytes<uint256>/);
  await page.keyboard.press("Escape");
  assert.ok(await card.isHidden());
  assert.ok(await page.locator("#formal-fullscreen").isVisible());
  await gas.click();
  await hover("@gas", /@gas/);
  assert.equal(await code.textContent(), nested.formal.text);
  await gas.click();
  assert.ok(await card.isHidden());
  assert.equal(await code.textContent(), nested.formal.reading);
  assert.ok(await page.locator("#source-panel").isVisible());
  await page.keyboard.press("Escape");
  assert.ok(await page.locator("#source-panel").isHidden());
  await page.keyboard.press("Escape");
  assert.ok(await page.locator("#formal-fullscreen").isHidden());
  const download = page.waitForEvent("download");
  await page.locator("#download-text").click();
  assert.equal(await readFile(await (await download).path(), "utf8"), nested.formal.text);

  await open("0x60026003015f5360015ff3");
  await hover("uint8", /^pack_bytes<uint8>/);
  await hover("+", /\+/);
  // A DOM-only lexer fixture. Every token inside the quotes would otherwise
  // have a dictionary entry. Hover and keyboard navigation must skip them.
  await open("0x61ab");
  await code.evaluate(pane => {
    pane.textContent = 'return abi.error_copy_window(buffer, 0, ascii"evm.slt + x0 == overlay", 0, len(buffer))';
  });
  for (const text of ["evm.slt", "+", "==", "overlay"]) {
    await hover("return", /^return/);
    const point = await termPoint(code, text);
    await page.mouse.move(point.x, point.y);
    await card.waitFor({state: "hidden", timeout: watchdog(2500)});
  }
  await hover("len", /^len\(/);
  await page.keyboard.press("F2");
  await page.keyboard.press("ArrowLeft");
  assert.match(await signature.textContent(), /^(?:ascii|buffer)/);
  await page.keyboard.press("Escape");
  await code.evaluate(pane => {
    pane.textContent = "@inline x7 = abi.cursor(buffer);\n@use(x7)\nset x22..x42 = x43..x63;\nloop -> (uint256*21) {}";
  });
  for (const word of ["@inline", "abi.cursor", "@use", "set", "x22..x42", "uint256*21"]) {
    const point = await termPoint(code, word);
    await page.mouse.move(point.x, point.y);
    await page.waitForFunction(expected =>
      CSS.highlights.get("lang-term")?.values().next().value.toString() === expected, word, {timeout: watchdog(2500)});
    assert.ok(await card.isVisible());
    if (word === "uint256*21") await checkRepeatedTypeHelp(page, 21);
    await page.keyboard.press("Escape");
  }
  await open("0x345f1215600a575f5ffd5b00");
  await hover("evm.slt", "evm.slt");
  await page.keyboard.press("Escape");
  await hover("!=", "!=");
  await open("0x346007575f5ffd5b00");
  for (const word of ["if", "==", "hex"]) {
    await hover(word, word);
    await page.keyboard.press("Escape");
  }
  await open("0x60043573" + "ff".repeat(20) + "165f5260205ff3");
  await hover("abi.head", /^abi\.head\(/);
  await page.keyboard.press("Escape");
  await hover("address", /^cast<address>\(/);
  await open("0x5f5f5f5f5f5f5ff100");
  await hover("call_into", /^evm\.call_into/);
  await hover("view", /^buffer\.view/);
  await page.keyboard.press("Escape");
  await page.setViewportSize({width: 390, height: 844});
  await code.scrollIntoViewIfNeeded();
  const tap = await termPoint(code, "call_into");
  await page.touchscreen.tap(tap.x, tap.y);
  await signature.filter({hasText: /^evm\.call_into/}).waitFor({timeout: watchdog(2500)});
  assert.ok(await card.evaluate(el => {
    const box = el.getBoundingClientRect();
    return box.left >= 0 && box.top >= 0 && box.right <= innerWidth && box.bottom <= innerHeight &&
      el.scrollWidth <= el.clientWidth;
  }));
  await page.locator("#term-close").tap();
  await page.locator("#term-help").tap();
  assert.ok(await card.isVisible());
  await page.locator("#raw-source").fill("0xf1");
  assert.ok(await card.isHidden());

  // Never show a definition from a different language commit.
  artifact.versions.language = "0".repeat(40);
  await page.route(origin + "/api/artifact", route => route.fulfill({
    contentType: "application/json", body: JSON.stringify({analysisMs: 1, artifact})
  }));
  await open(bytes);
  assert.ok(await page.locator("#term-help").isHidden());
  assert.equal(await code.textContent(), artifact.formal.reading);
  assert.deepEqual(errors, []);
});

// The wire fixture controls both sets of printed spans. Two identical
// parameter reads swap order, and a guard and its continuation reuse x2.
test("single-use expressions keep their original checkpoints and exact nested reading positions",
    {timeout: watchdog(30000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const api = origin + "/api/artifact";
  const source = "0x5f3560e01c6311223344146017576024355f5260205ffd5b600435600435015f5260205ff3";
  const {artifact} = await (await fetch(api, {method: "POST", body: source})).json();
  const {formal} = artifact;
  assert.equal(formal.certificate.kind, "structured");
  const prefix = formal.text.split("\n", 2).join("\n") + "\n";
  const text = prefix + [
    "@gas(2) @inline x0 = evm.calldataload(0);",
    "@inline x1 = @gas(3) @gas(3) (@use(x0) >> 224);",
    "@gas(3) @gas(3) @gas(3) @gas(10) if (0x11223344 != @use(x1)) {",
    "  @inline x2 = @gas(3) abi.head(1);",
    "  @gas(2) @gas(memory(3, 0, 32, 0)) @gas(3) @gas(2) revert pack_bytes<uint256>(@use(x2))",
    "};",
    "@inline x2 = @gas(1) @gas(3) abi.head(0);",
    "@inline x3 = @gas(3) abi.head(0);",
    "@inline x4 = @gas(3) (@use(x3) + @use(x2));",
    "@gas(2) @gas(memory(3, 0, 32, 0)) @gas(3) @gas(2) return pack_bytes<uint256>(@use(x4))"
  ].join("\n");
  const condition = "(0x11223344 != (evm.calldataload(0) >> 224))";
  const sum = "(abi.head(0) + abi.head(0))";
  const reading = "if " + condition + " {\n  revert pack_bytes<uint256>(abi.head(1))\n};\n" +
    "return pack_bytes<uint256>(" + sum + ")";
  const span = (start, written, readingStart, shown = written) => {
    assert.equal(text.slice(start, start + written.length), written);
    assert.equal(reading.slice(readingStart, readingStart + shown.length), shown);
    return {start, end: start + written.length, readingStart, readingEnd: readingStart + shown.length};
  };
  const located = (pc, role, pos) => {
    const step = formal.certificate.rows.findIndex(row => row.pc === pc);
    const kind = role === "resource" ? "gas-checkpoint" : "operation";
    const origins = [{kind, pc, hirIndex: pc, start: pc, end: pc + 1}];
    return {...pos, id: step + "." + role, step, role, origins, precision: "direct"};
  };
  const first = span(text.indexOf("abi.head(0)"), "abi.head(0)", reading.lastIndexOf("abi.head(0)"));
  const second = span(text.lastIndexOf("abi.head(0)"), "abi.head(0)", reading.indexOf("abi.head(0)"));
  const selector = span(text.indexOf("(0x11223344"), "(0x11223344 != @use(x1))",
    reading.indexOf(condition), condition);
  const fee = read => span(text.lastIndexOf("@gas(3)", read.start) + 5, "3", read.readingStart, "abi.head(0)");
  const mapping = [
    located(0, "resource", span(prefix.length + 5, "2", 0, reading)),
    located(1, "value", span(text.indexOf("evm.calldataload"), "evm.calldataload(0)", reading.indexOf("evm.calldataload"))),
    located(13, "statement", selector),
    located(16, "value", span(text.indexOf("abi.head(1)"), "abi.head(1)", reading.indexOf("abi.head(1)"))),
    located(24, "resource", fee(first)), located(27, "resource", fee(second)),
    located(26, "value", first), located(29, "value", second),
    located(30, "value", span(text.indexOf("(@use(x3)"), "(@use(x3) + @use(x2))", reading.indexOf(sum), sum)),
    located(32, "value", span(text.indexOf("@use(x4)"), "@use(x4)", reading.indexOf(sum), sum)),
    located(36, "statement", span(prefix.length, text.slice(prefix.length), 0, reading))
  ];
  const layouts = [{...selector, selector: "0x11223344", params: [
    {...first, word: 0, offset: 4, kind: "word", candidate: "unknown", evidence: ["head"], fields: []}
  ]}];
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser);
  const code = page.locator("#formal-code");
  const load = async (projection = {}, links = mapping, problem) => {
    const data = {...artifact, formal: {...formal, text, reading, ...projection}, mapping: links, layouts};
    await page.route(api, route => route.fulfill({json: {analysisMs: 1, artifact: data}}), {times: 1});
    await page.goto(origin + "/decompiler?source=" + source);
    if (!problem) return code.waitFor({timeout: watchdog(2500)});
    await page.locator("#artifact-progress").filter({hasText: problem}).waitFor({timeout: watchdog(2500)});
    assert.ok(await page.locator("#artifact-result").isHidden());
  };
  await load();
  assert.equal(await code.textContent(), reading);
  await page.locator("#toggle-abi").click();
  await page.locator("#abi-jump").click();
  assert.equal(await page.evaluate(() => CSS.highlights.get("abi-target").values().next().value.toString()), condition);
  await page.locator("#toggle-abi").click();
  const reads = code.locator(".role-value").filter({hasText: /^abi\.head\(0\)$/});
  await reads.first().click();
  assert.equal(await page.locator("tr.linked").getAttribute("data-pc"), "29");
  await reads.last().click();
  assert.equal(await page.locator("tr.linked").getAttribute("data-pc"), "26");
  await page.locator('[data-hir-index="24"]').click();
  assert.equal(await code.textContent(), text);
  assert.equal(await code.locator(".role-resource.linked").textContent(), "3");
  for (const m of mapping) {
    assert.equal(await code.locator('[data-occurrence="' + m.id + '"]').textContent(), text.slice(m.start, m.end));
  }

  const move = (pc, pos) => mapping.map(m => m.origins[0].pc === pc ? {...m, ...pos} : m);
  await load({}, move(26, {readingStart: second.readingStart, readingEnd: second.readingEnd}), "正式文本与阅读位置不一致");
  await load({}, move(32, {start: text.indexOf("@use(x4)") + 1}), "正式文本与阅读位置不一致");
  await load({}, move(24, {readingStart: second.readingStart}), "资源检查点与证书行不一致");
  const swapped = mapping.map(m => m.origins[0].pc === 24 ? {...m, ...fee(second)} :
    m.origins[0].pc === 27 ? {...m, ...fee(first)} : m);
  await load({}, swapped, "资源检查点与证书行不一致");
  for (const broken of [
    text.replace("@use(x4)", "@use(x9)"), text.replace("@use(x3)", "@use(x2)"),
    text.replace("@use(x0)", "@use(x1)"), text.replace("@use(x4)", "x4"),
    text.replace("@inline x1", "@inline x0"), text.replace("if ", "stop;\nif "),
    text.replace("@inline x0", "@inline x00"), text.replace("abi.head(1)", 'ascii"@use(x2)"')
  ]) await load({text: broken}, mapping, "高级语言正文与正式文本不一致");
  await load({reading: reading.replace(">> 224", ">> 225")}, mapping, "高级语言正文与正式文本不一致");
  // An adversarial chain must reach the bad final byte without overflowing
  // the JS stack or making a separate copy of each intermediate expansion.
  const chain = Array.from({length: 12000}, (_, i) =>
    "@inline x" + i + " = " + (i ? "@use(x" + (i - 1) + ")" : "1") + ";\n").join("");
  await load({text: prefix + chain + "return @use(x11999)", reading: "return 2"}, mapping,
    "高级语言正文与正式文本不一致");
});

async function sharedOffsetPage(t, bytes) {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const api = origin + "/api/artifact", source = "0x" + bytes;
  const {artifact} = await (await fetch(api, {method: "POST", body: source})).json();
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser);
  const code = page.locator("#formal-code");
  const open = async formal => {
    await page.route(api, route => route.fulfill({json: {
      analysisMs: 1, artifact: {...artifact, formal}
    }}), {times: 1});
    await page.goto(origin + "/decompiler?source=" + source);
  };
  const reject = async (formal, problem = "函数声明、调用位置与正文不一致") => {
    await open(formal);
    await page.locator("#artifact-progress").filter({hasText: problem})
      .waitFor({timeout: watchdog(2500)});
    assert.ok(await page.locator("#artifact-result").isHidden());
  };
  await open(artifact.formal);
  await code.waitFor();
  assert.equal(await code.textContent(), artifact.formal.reading);
  return {page, code, formal:artifact.formal, reject};
}

test("shared length checks can charge the literal value of a caller's immutable offset",
    {timeout: watchdog(30000)}, async t => {
  // Reading the initial cursor binds x1 to 128. An intervening write at
  // CALLDATASIZE keeps the contents unknown. Repeat to enable sharing.
  let bytes = "60806040523461000b57fe5b604051";
  for (let i = 0; i < 23; i++) {
    bytes += "34365280515f10";
    const dest = (bytes.length / 2 + 5).toString(16).padStart(4, "0");
    bytes += "61" + dest + "57fe5b";
  }
  const {page, code, formal, reject} = await sharedOffsetPage(t, bytes + "5000");
  const [def] = formal.certificate.functions;
  assert.equal(def.calls.length, 23);
  assert.ok(formal.reading.includes("let x1 = 128;"));
  for (const use of def.calls) {
    assert.equal(formal.reading.slice(use.readingStart, use.readingEnd), "f0(buffer, x1)");
    assert.ok(formal.text.slice(use.start, use.end).includes("memory(3, 128, 32, 0)"));
  }
  for (const mode of ["reading", "text"]) {
    if (mode === "text") await page.locator("#toggle-gas").click();
    const first = def.calls[0];
    await inspectToken(page, code, "f0", mode === "reading" ? first.readingStart : first.start);
    assert.match(await page.locator("#term-rule").textContent(), /字节偏移 x1 .*长度是否非零/);
    await page.keyboard.press("Escape");
  }
  // Preserve every offset. A different price or a mutable declaration
  // cannot justify replacing this particular x1 by the literal 128.
  for (const projection of [
    {...formal, text: formal.text.replace("memory(3, 128, 32, 0)", "memory(3, 129, 32, 0)")},
    {...formal, text: formal.text.replace("let x1 =", "mut x1 ="),
      reading: formal.reading.replace("let x1 =", "mut x1 =")},
  ]) {
    await reject(projection);
  }
});

// Keep the dispatch prefix identical while varying the internal call
// patterns. Offsets are absolute EVM byte positions.
function withSelectorBodies(start, count, emit) {
  let bytes = start + "5f3560e01c";
  const targets = [];
  for (let i = 0; i < count; i++) {
    bytes += "8063" + (0x10100200 + i).toString(16) + "1461";
    targets.push(bytes.length);
    bytes += "000057";
  }
  bytes += "fe";
  for (const [i, pos] of targets.entries()) {
    const pc = bytes.length / 2;
    bytes = bytes.slice(0, pos) + pc.toString(16).padStart(4, "0") + bytes.slice(pos + 4);
    bytes += emit(i, pc);
  }
  return bytes;
}

function sharedTupleProgram(withImage) {
  // Seven entries share three word results. Check the offset in the
  // second slot after each of six potentially overlapping writes.
  return withSelectorBodies("6080604052", 7, (_, pc) => {
    let body = "5b5060043580600355";
    // Keep the length, cursor and end, or return the updated byte image.
    body += withImage ? "80602002604051816020018101604052828152" :
      "602002604051816020018101806002555f55";
    for (let j = 0; j < 6; j++) {
      body += "34365280515f10";
      body += "61" + (pc + body.length / 2 + 5).toString(16).padStart(4, "0") + "57fe5b";
    }
    return body + "5f5560015560c05ff300";
  });
}

function sharedPayloadProgram() {
  // Three identical exits share the second part of an error frame.
  // The remaining messages keep the first part in a separate helper.
  return withSelectorBodies("34604052", 12, i => {
    const message = Buffer.from(i < 3 ? "VERIFY FIRST" : "CHECK " + String.fromCharCode(65 + i) + ".".repeat(i));
    const hex = n => n.toString(16).padStart(2, "0");
    return "5b50604080516308c379a060e01b81526020600482015260" + hex(message.length) + "6024820152" +
      "60" + hex(8 * (32 - message.length)) + "60020a" + hex(0x5f + message.length) + message.toString("hex") +
      "02604482015290519081900360640190fd";
  });
}

function loopExitWordProgram() {
  // A bound load occupies the extra slot before four loop registers.
  // The third register carries a calldata word to all seven writes.
  let bytes = "335f525f5f356020355f5b815180518210156100235750600101926001019261000a565b600355600455600555";
  for (let i = 0; i < 7; i++) {
    bytes += "60" + (45 + i).toString(16) + "5f35";
    bytes += "806020526003018060405260040180606052600501806080526006018060a0526007018060c052";
    bytes += "60" + (59 + i).toString(16) + "83018152505060a05fa0";
  }
  return bytes + "60065500";
}

test("a folded length offset follows the correct result of a shared tuple",
    {timeout: watchdog(30000)}, async t => {
  const bytes = sharedTupleProgram(false);
  const {page, code, formal, reject} = await sharedOffsetPage(t, bytes);
  const [producer, reader] = formal.certificate.functions;
  assert.equal(producer.calls.length, 7);
  assert.equal(reader.calls.length, 42);
  assert.ok(formal.reading.includes("let x2 = 128;"));
  assert.ok(formal.reading.includes("let (x4, x5, x7) = f0(x2);"));
  for (const use of reader.calls) {
    assert.equal(formal.reading.slice(use.readingStart, use.readingEnd), "f1(buffer, x5)");
    assert.ok(formal.text.slice(use.start, use.end).includes("memory(3, 128, 32, 0)"));
  }
  await inspectToken(page, code, "f1", reader.calls.at(-1).readingStart);
  assert.match(await page.locator("#term-rule").textContent(), /字节偏移 x5 .*长度是否非零/);
  await page.keyboard.press("Escape");
  // Every substitution keeps both projections and all offsets aligned.
  for (const [from, to] of [
    ["x4, x5, x7", "x5, x4, x7"],
    ["uint256*3", "uint256*2"],
    ["(x1..x3)", "(x1..x4)"],
  ]) {
    assert.ok(formal.text.includes(from) && formal.reading.includes(from));
    await reject({...formal, text: formal.text.replace(from, to), reading: formal.reading.replace(from, to)});
  }
});

test("a folded offset and its returned byte image need distinct, visible results",
    {timeout: watchdog(30000)}, async t => {
  const {formal, reject} = await sharedOffsetPage(t, sharedTupleProgram(true));
  assert.ok(formal.reading.includes("let x3 = 128;"));
  assert.ok(formal.reading.includes("let (x4, x5, x7) = f0(buffer, x2);\n  buffer = x7;"));
  assert.equal(formal.certificate.functions[1].calls.length, 42);
  const result = "(x2, x3, x6)";
  assert.ok(formal.text.includes(result) && formal.reading.includes(result));
  // x2 and x3 already return words. x4 is inlined in the declaration.
  for (const wrong of ["x2", "x3", "x4"]) {
    const altered = "(x2, x3, " + wrong + ")";
    await reject({...formal, text: formal.text.replace(result, altered),
      reading: formal.reading.replace(result, altered)});
  }
});

test("a loop can return a new first word without shifting the origin of a later write",
    {timeout: watchdog(30000)}, async t => {
  const {page, code, formal, reject} = await sharedOffsetPage(t, loopExitWordProgram());
  assert.ok(formal.reading.includes("let (x3..x7) = {"));
  assert.ok(formal.reading.includes("let x1 = evm.calldataload(0);"));
  const sites = formal.certificate.functions[0].calls;
  assert.equal(sites.length, 7);
  for (const [i, call] of sites.entries()) {
    const line = formal.reading.slice(call.readingEnd).split("\n")[1];
    assert.ok(line.endsWith("pack_bytes<uint256>((x6 + " + (59 + i) + ")));"));
  }
  await page.locator("#toggle-gas").click();
  assert.equal(await code.textContent(), formal.text);
  for (const [from, to] of [
    ["(0, x2, x1, 0)", "(0, x1, x2, 0)"],
    ["break (x16, x8, x9, x10, x11)", "break (x16, x8, x9, x11, x10)"],
    ["(x18, x9, x10, x19)", "(x18, x9, x11, x19)"],
    ["(x6 + 59)", "(x7 + 59)"]
  ]) {
    assert.ok(formal.text.includes(from) && formal.reading.includes(from));
    await reject({...formal, text:formal.text.replace(from, to), reading:formal.reading.replace(from, to)},
      "缓冲区写入、费用与来源位置不一致");
  }
});

test("a shared exit keeps the returned payload separate from the installed image",
    {timeout: watchdog(30000)}, async t => {
  const {page, code, formal, reject} = await sharedOffsetPage(t, sharedPayloadProgram());
  const calls = formal.certificate.functions[1].calls;
  assert.equal(calls.length, 3);
  assert.ok(formal.reading.includes("buffer = x6;\n  revert slice_zero_padded(x7, x8, x10)"));
  await inspectToken(page, code, "f1", calls[0].readingStart);
  assert.match(await page.locator("#term-rule").textContent(), /x4 是上一条 f0 调用返回的缓冲区/);
  await page.keyboard.press("Escape");
  // Offsets stay unchanged. Swapping the two word results also keeps
  // the slice and its charge in sync, but changes their actual producers.
  for (const [from, to, problem] of [
    ["(x5, x6, x7, x3)", "(x3, x6, x7, x5)"],
    ["buffer = x6;", "buffer = x7;"],
    ["(x7, x8, x10, x6)", "(x7, x10, x8, x6)", "缓冲区写入、费用与来源位置不一致"]
  ]) {
    assert.ok(formal.text.includes(from) && formal.reading.includes(from));
    await reject({...formal, text:formal.text.replace(from, to), reading:formal.reading.replace(from, to)}, problem);
  }
  await reject({...formal, text: formal.text.replace("memory(0, x8, x10, 0)", "memory(0, x8, x11, 0)")});
});

test("retired conditional syntax cannot be displayed with internally consistent offsets",
    {timeout: watchdog(30000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const api = origin + "/api/artifact";
  const source = "0x346007575f5ffd5b00";
  const {artifact} = await (await fetch(api, {method: "POST", body: source})).json();
  const {formal} = artifact;
  assert.equal(formal.reading, 'if (evm.callvalue() == 0) { revert hex"" };\nstop');
  // All anchors follow the first keyword. Move them with the old spelling
  // so a stale packet cannot be rejected just because a span is misaligned.
  const legacy = s => s.replace("if (evm.callvalue() ==", "unless (evm.callvalue() !=");
  const data = {...artifact,
    formal: {...formal, text: legacy(formal.text), reading: legacy(formal.reading)},
    mapping: artifact.mapping.map(m => ({...m, start: m.start + 4, end: m.end + 4,
      readingStart: m.readingStart + 4, readingEnd: m.readingEnd + 4}))};
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser);
  await page.route(api, route => route.fulfill({json: {analysisMs: 1, artifact: data}}));
  await page.goto(origin + "/decompiler?source=" + source);
  await page.locator("#artifact-progress").filter({hasText: "旧版条件语法"}).waitFor({timeout: watchdog(2500)});
  assert.ok(await page.locator("#artifact-result").isHidden());
});

// A mocked wire image isolates shared payload positions from the backend's
// choice of which Solidity error templates to abbreviate.
test("both error frames validate exact role and gas anchors before revealing a common payload",
    {timeout: watchdog(30000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const api = origin + "/api/artifact";
  const source = "0x34" + "6000".repeat(10) + "5f5ffd";
  const {artifact} = await (await fetch(api, {method: "POST", body: source})).json();
  const {formal} = artifact, {rows} = formal.certificate;
  const prefix = formal.text.split("\n", 2).join("\n") + "\n";
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport: {width: 390, height: 844}});
  const code = page.locator("#formal-code");
  for (const [kind, message] of [["words", 'ascii"Move: NOT ENOUGH (x0) unless false"'], ["copy", 'hex"00feff"']]) {
    const roles = ["@base", "@arg", "@size", "@data", "@reload"];
    if (kind === "words") roles.push("@delta");
    roles.push("@length");
    const payload = "abi.error_" + kind + "(buffer, " + message + ")";
    const reading = "revert " + payload;
    const text = prefix + "@gas(3) @frame(x15) " + roles.map(r => "@gas(3) " + r + " ").join("") +
      "@gas(2) @gas(2) " + reading;
    const mapping = [];
    const mark = (step, role, start, width, readingStart) => {
      const {pc} = rows[step];
      const kind = role === "resource" ? "gas-checkpoint" : "operation";
      mapping.push({step, role, id: step + "." + role, precision: "direct",
        start, end: start + width, readingStart, readingEnd: reading.length,
        origins: [{pc, hirIndex: pc, kind, start: pc, end: pc + 1}]});
    };
    mark(1, "resource", prefix.length + 5, 1, 0);
    for (const [i, role] of roles.entries()) {
      const pos = text.indexOf(role);
      mark(i + 2, "resource", pos - 3, 1, 7);
      mark(i + 2, "value", pos, role.length, 7);
    }
    mark(rows.length - 3, "resource", text.indexOf("@gas(2)") + 5, 1, 0);
    mark(rows.length - 2, "resource", text.lastIndexOf("@gas(2)") + 5, 1, 0);
    mark(rows.length - 1, "statement", text.indexOf("revert "), reading.length, 0);
    mark(rows.length - 1, "value", text.indexOf(payload), payload.length, 7);
    const load = async (document, links, problem) => {
      const data = {...artifact, formal: {...formal, reading, text: document}, mapping: links};
      await page.route(api, route => route.fulfill({json: {analysisMs: 1, artifact: data}}), {times: 1});
      await page.goto(origin + "/decompiler?source=" + source);
      if (!problem) return code.waitFor({timeout: watchdog(2500)});
      await page.locator("#artifact-progress").filter({hasText: problem}).waitFor({timeout: watchdog(2500)});
      assert.ok(await page.locator("#artifact-result").isHidden());
    };
    await load(text, mapping);
    assert.equal(await code.textContent(), reading);
    assert.deepEqual(await code.locator(".role-value").allTextContents(), Array(roles.length + 1).fill(payload));
    await page.locator("#toggle-gas").click();
    assert.equal(await code.textContent(), text);
    assert.deepEqual(await code.locator(".role-value").allTextContents(), [...roles, payload]);
    await code.locator(".role-value").first().click();
    assert.equal(await page.locator("tr.linked").getAttribute("data-pc"), String(rows[2].pc));
    await code.locator(".role-value").filter({hasText: /^@length$/}).click();
    for (const expected of [payload, "@length"]) {
      await page.locator("#toggle-gas").click();
      const selected = code.locator(".linked");
      assert.equal(await selected.textContent(), expected);
      assert.ok(await selected.evaluate(el => {
        const rect = el.getBoundingClientRect(), pane = el.closest("pre").getBoundingClientRect();
        return rect.left < pane.right && rect.right > pane.left && rect.top < pane.bottom && rect.bottom > pane.top;
      }));
    }

    const conflict = "高级语言正文与正式文本不一致";
    await load(text.replace("@reload", "@size"), mapping, conflict);
    await load(kind === "words" ? text.replace("@delta ", "") : text.replace("@length", "@delta @length"), mapping, conflict);
    await load(text.replace(message, 'hex"abc"'), mapping, conflict);
    const alter = (id, patch) => mapping.map(m => m.id === id ? {...m, ...patch} : m);
    await load(text, alter("2.value", {end: text.indexOf("@arg") + 4}), "正式文本与阅读位置不一致");
    await load(text, alter("2.resource", {readingStart: 0}), "资源检查点与证书行不一致");
    await load(text, alter(rows.length - 2 + ".resource", {readingStart: 7}), "资源检查点与证书行不一致");
  }
});

test("conditional gas links return to the retained comparison in both projections",
    {timeout: watchdog(30000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport:{width:360, height:780}});
  const errors = [];
  page.on("pageerror", err => errors.push(err.message));
  const src = "0x5f3560203581818181106100135790610014565b5b8061001d575f80fd5b9190929081811061002e579061002f565b5b60005260205260405260605260805ff3";
  const api = origin + "/api/artifact";
  const code = page.locator("#formal-code");
  const response = page.waitForResponse(api);
  await page.goto(origin + "/decompiler?source=" + src);
  const {artifact} = await (await response).json();
  await code.waitFor();
  const {text, reading} = artifact.formal;
  assert.equal(await code.textContent(), reading);
  assert.equal(reading.split("if (x1 < x0)").length, 2);
  const bit = page.locator("#occurrence-links .choice-link");
  for (const [pc, word, cost, when] of [[46, "branch(x4, 1, 0)", 1, "真"], [45, "branch(x4, 0, 8)", 8, "假"]]) {
    if (!await page.locator("#source-panel").isVisible()) await page.locator("#toggle-source").click();
    await page.locator('[data-hir-index="' + pc + '"]').click();
    assert.equal(await code.textContent(), text);
    assert.equal(await code.locator(".role-resource.linked").textContent(), word);
    assert.equal(await bit.textContent(), "x4 为" + when + "时扣 " + cost + " gas · 查看判断");
    const preview = page.locator("#occurrence-links .fee-preview");
    await preview.locator("summary").click();
    const paths = preview.locator(".fee-switch button");
    assert.deepEqual(await paths.allTextContents(), ["真 · 1 gas", "假 · 14 gas"]);
    assert.equal(await paths.nth(pc === 46 ? 0 : 1).getAttribute("aria-pressed"), "true");
    const budget = preview.getByRole("slider");
    await paths.nth(1).click();
    await budget.press("Home");
    const status = preview.getByRole("status").last();
    assert.match(await status.textContent(), /PC 41 需要 3 gas，余 0，支付失败/);
    assert.equal(await preview.locator(".skipped").count(), 2);
    await budget.evaluate(input => {
      input.value = 6;
      input.dispatchEvent(new Event("input"));
    });
    assert.match(await status.textContent(), /PC 45 需要 8 gas，余 0，支付失败/);
    assert.deepEqual(await preview.locator(".paid b").allTextContents(), ["3", "3"]);
    await paths.nth(0).click();
    assert.match(await status.textContent(), /本组付完，剩余 5 gas/);
    await budget.press("Home");
    assert.match(await status.textContent(), /PC 46 需要 1 gas，余 0，支付失败/);
    await budget.press("End");
    await paths.nth(1).click();
    assert.match(await status.textContent(), /本组付完，剩余 0 gas/);
    assert.equal(await preview.locator(".failed").count(), 0);
    assert.equal(await code.textContent(), text);
    await preview.locator("summary").click();
    await bit.click();
    assert.ok((await code.locator(".linked").allTextContents()).includes("(x1 < x0)"));
    assert.match(await page.locator("#selection-info").textContent(), /31\.statement/);
    await page.locator("#toggle-gas").click();
    assert.equal(await code.textContent(), reading);
    assert.ok((await code.locator(".linked").allTextContents()).includes("(x1 < x0)"));
  }
  for (const invalid of ["branch(x5, 1, 0)", "branch(x4, 2, 0)", "branch(x4, 0, 1)", "branch(x4, 1, 1)"]) {
    const edited = {...artifact, formal:{...artifact.formal, text:text.replace("branch(x4, 1, 0)", invalid)}};
    await page.route(api, route => route.fulfill({json: {analysisMs:1, artifact:edited}}), {times:1});
    await page.goto(origin + "/decompiler?source=" + src);
    await page.locator("#artifact-progress").filter({hasText:/资源检查点|高级语言正文|条件费用/}).waitFor({timeout:watchdog(5000)});
    assert.ok(await page.locator("#artifact-result").isHidden());
  }
  assert.deepEqual(errors, []);
});

test("array fields keep their element indices and offsets in both projections",
    {timeout: watchdog(30000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport: {width: 1140, height: 830}});
  const errors = [];
  page.on("pageerror", err => errors.push(err.message));
  const source = "0x5f3560e01c6312345678146011575f80fd5b60043580806004013560a00201602401369011606657" +
    "806024013573" + "ff".repeat(20) + "165f52806044013560ff166020528060c4013567" +
    "ff".repeat(8) + "1660405260605ff35b5f5ffd";
  const pending = page.waitForResponse(origin + "/api/artifact");
  await page.goto(origin + "/decompiler?source=" + source);
  const {artifact} = await (await pending).json();
  const [arg] = artifact.layouts[0].params;
  assert.deepEqual(arg.fields.map(f => f.offset), [32, 64, 192]);
  const code = page.locator("#formal-code"), panel = page.locator("#abi-layouts");
  await code.waitFor();
  await page.locator("#toggle-abi").click();
  for (const view of ["reading", "text"]) {
    if (view === "text") await page.locator("#toggle-gas").click();
    const rows = page.locator("#abi-rows tr");
    assert.equal(await rows.count(), 4);
    assert.match(await rows.nth(0).textContent(), /unknown\[\].*步长 160 字节/);
    assert.match(await rows.nth(1).textContent(), /元素 0.*address.*字段 \+0 · x3 \+ 32/);
    assert.match(await rows.nth(2).textContent(), /元素 0.*uint8.*字段 \+32 · x3 \+ 64/);
    assert.match(await rows.nth(3).textContent(), /元素 1.*uint64.*字段 \+0 · x3 \+ 192/);
    for (const [link, item] of [[panel.getByRole("button", {name: /长度/}), arg.lengthRead],
        ...arg.fields.map((f, k) => [rows.nth(k + 1).getByRole("button"), f])]) {
      await link.click();
      const pos = view === "text" ? [item.start, item.end] : [item.readingStart, item.readingEnd];
      assert.equal(await code.evaluate(() => CSS.highlights.get("abi-target").values().next().value.toString()),
        Buffer.from(artifact.formal[view]).subarray(...pos).toString());
    }
    await panel.getByRole("button", {name: /arg0/}).click();
    assert.equal(await code.textContent(), artifact.formal[view]);
  }
  await page.setViewportSize({width: 360, height: 720});
  assert.ok(await panel.evaluate(el => el.scrollWidth <= el.clientWidth));
  assert.deepEqual(errors, []);
});

test("large artifacts preserve the CLI byte stream across response pieces and connections",
    {timeout: watchdog(30000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const input = (await readFile(core + fixture, "utf8")).trim();
  const canonical = await new Promise((ok, fail) =>
    execFile(core + ".lake/build/bin/decompile", ["--artifact", input],
      {cwd: core, encoding: "utf8", maxBuffer: 16 * 1024 * 1024},
      (err, stdout) => err ? fail(err) : ok(stdout.trimEnd())));
  assert.ok(Buffer.byteLength(canonical) > 32768 + 1048576);
  for (const headers of [{Connection:"close"}, {}, {}]) {
    const response = await fetch(origin + "/api/artifact", {method:"POST", body:"0x" + input, headers});
    assert.equal(response.status, 200);
    const raw = await response.text();
    assert.equal(Number(response.headers.get("content-length")), Buffer.byteLength(raw));
    assert.equal(response.headers.get("cache-control"), "no-store");
    const start = /^\{"analysisMs":\d+,"artifact":/.exec(raw);
    assert.ok(start && raw.endsWith("}"));
    assert.ok(raw.slice(start[0].length, -1) === canonical);
  }
});

test("the declaration card follows a chain of operands in both views and returns to the original use",
    {timeout: watchdog(30000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport:{width:390,height:820},hasTouch:true});
  const errors = [];
  page.on("pageerror", err => errors.push(err.message));
  const reply = page.waitForResponse(origin + "/api/artifact");
  await page.goto(origin + "/decompiler?source=0x3480548054800101015f5260205ff3");
  const {artifact} = await (await reply).json();
  const code = page.locator("#formal-code"), card = page.locator("#term-card");
  const sample = card.locator("#term-example");
  const selected = () => code.evaluate(el => {
    const range = CSS.highlights.get("lang-term").values().next().value;
    const before = new Range();
    before.selectNodeContents(el);
    before.setEnd(range.startContainer, range.startOffset);
    return [before.toString().length,range.toString()];
  });
  await code.waitFor();
  for (const mode of ["reading", "text"]) {
    if (mode === "text") await page.locator("#toggle-gas").click();
    const content = artifact.formal[mode];
    assert.equal(await code.textContent(), content);
    await code.evaluate(el => {
      const walker = document.createTreeWalker(el, NodeFilter.SHOW_TEXT);
      let chosen;
      while (walker.nextNode()) {
        const node = walker.currentNode;
        const site = node.data.lastIndexOf("x2");
        if (site < 0) continue;
        chosen = new Range();
        chosen.setStart(node,site);
        chosen.setEnd(node,site+2);
      }
      el.focus();
      getSelection().removeAllRanges();
      getSelection().addRange(chosen);
    });
    await page.keyboard.press("F2");
    await sample.filter({hasText:"evm.sload(x1)"}).waitFor();
    const original = await selected();
    assert.deepEqual(original,[content.lastIndexOf("x2"),"x2"]);
    await card.getByRole("button", {name:"跟踪引用 x1"}).tap();
    assert.match(await sample.textContent(),/evm\.sload\(x0\)/);
    const middle = await selected();
    assert.equal(middle[1],"x1");
    await card.getByRole("button", {name:"跟踪引用 x0"}).click();
    assert.match(await sample.textContent(),/evm\.callvalue\(\)/);
    assert.equal((await selected())[1],"x0");
    assert.ok(await card.evaluate(e => e.scrollWidth <= e.clientWidth));
    await card.getByRole("button", {name:"回到上一层 x1"}).click();
    assert.deepEqual(await selected(),middle);
    await card.getByRole("button", {name:"回到上一层 x2"}).click();
    assert.deepEqual(await selected(),original);
    await page.keyboard.press("Escape");
    assert.ok(await card.isHidden());
    assert.equal(await code.textContent(),content);
  }
  assert.deepEqual(errors, []);
});

// DOM-only syntax samples. These are deliberately not artifact packets.
// Keep the branch scanner independent of the backend's current spelling.
async function outlinePage(t) {
  const browser = await chromium.launch({executablePath:process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport:{width:1380,height:840}});
  const errors = [];
  page.on("pageerror", e => errors.push(e.message));
  const files = ["index.html", "viewer.css", "sections.js", "lang-help.js", "lang-semantics.js"];
  await page.route("**/*", route => {
    const url = new URL(route.request().url()), file = url.pathname.slice(1);
    if (url.origin === "http://127.0.0.1") {
      if (files.includes(file)) return route.fulfill({path:root + "web/" + file});
      if (file === "viewer.js") return route.fulfill({contentType:"text/javascript", body:""});
      if (file === "favicon.ico") return route.fulfill({status:204});
    }
    errors.push(url.href);
    return route.abort();
  });
  await page.goto("http://127.0.0.1/index.html");
  return {page, errors};
}

async function showOutline(page, text, functions = []) {
  await page.evaluate(async ({text, functions}) => {
    const {mountSections} = await import("/sections.js");
    const {createTermHelp, rangesAt, revealText} = await import("/lang-help.js");
    const {languageVersion} = await import("/lang-semantics.js");
    const $ = id => document.getElementById(id), code = $("formal-code");
    $("artifact").hidden = $("artifact-result").hidden = false;
    const bytes = new TextEncoder().encode(text);
    const view = {root:{lo:0,hi:bytes.length,children:[]}, bytes,
      slice:(a,b) => new TextDecoder().decode(bytes.subarray(a,b)),
      lines:() => ({count:text.split("\n").length})};
    const sections = mountSections({reading:view,full:view,functions}, code, {
      range: (v,a,b) => rangesAt(code, [[v.slice(0,a).length, v.slice(0,b).length]]).next().value,
      reveal: range => revealText(code, range.getClientRects()[0], true)
    }, new AbortController().signal);
    sections.render(false);
    code.textContent = text;
    sections.paint();
    createTermHelp(code).setVersion(languageVersion);
    $("artifact").scrollIntoView();
  }, {text, functions});
}

test("a checked scalar choice labels the success flag without suggesting a buffer read",
    {timeout: watchdog(25000)}, async t => {
  const {page, errors} = await outlinePage(t);
  const header = "fn f0(x0: uint256) -> (uint256, bool) {";
  const text = [header, "  if (x0 != 0) {", "    (x0, true)", "  } else {", "    (0, false)", "  }", "}", "",
    "let x0 = evm.callvalue();", "let (x1, x2) = f0(x0);", 'if !(x2) { revert hex"" };',
    "let (x3, x4) = f0(x1);", 'if !(x4) { revert hex"" };', "stop"].join("\n");
  // Supply the same display metadata that functionsIn produces after checking both guards.
  const span = (start, end) => ({start, end, readingStart:start, readingEnd:end});
  const calls = [...text.matchAll(/f0\(x\d+\)/g)].map(m => span(m.index, m.index + m[0].length));
  await showOutline(page, text, [{id:0, header, start:0, readingStart:0, checked:true, buffered:false,
    body:span(text.indexOf("if "), text.indexOf("\n}")), calls}]);
  const label = await page.locator("#section-f0").textContent();
  assert.match(label, /检查条件并取值 · 返回 uint256 和成功标志，标志为 false 时调用方回滚/);
  assert.doesNotMatch(label, /缓冲区/);
  assert.deepEqual(errors, []);
});

test("storage hints require matching loads within the local lexical scope",
    {timeout: watchdog(25000)}, async t => {
  const {page, errors} = await outlinePage(t);
  const text = [
    'let x1 = evm.caller();',
    'let x2 = slot.mapping(5, x1);',
    'let x3 = abi.head(1);',
    'let x4 = evm.sload(x2);',
    'evm.sstore(x2, (x4 + x3));',
    'evm.tstore(x2, (x4 + x3));',
    'evm.sstore(6, (x4 - x3));',
    'let x5 = if (x3 == 0) {',
    '  let x2 = 7;',
    '  evm.sstore(x2, (x4 - x3));',
    '  evm.sstore(x2, x3);',
    '  0',
    '} else {',
    '  evm.sstore(x2, x3);',
    '  1',
    '};',
    'evm.sstore(x2, x5);',
    'evm.sstore(x2, (x4 - x3));',
    'let x4 = evm.tload(x2);',
    'evm.tstore(x2, (x4 - x3));',
    'evm.sstore(x2, (x4 - x3));',
    'mut x3 = 4;',
    'evm.sstore(x2, x3);',
    'let x1 = evm.caller();',
    'let (x1, x2) = (1, 2);',
    'evm.sstore(1, x1);',
    'evm.sstore(3, x8);',
    'return ascii"evm.sstore(4, evm.caller())"'
  ].join("\n");
  await showOutline(page, text);
  await page.locator("#outline-toggle").click();
  await page.locator('#outline-options [data-group="write"]').click();
  const rows = page.locator("#outline-rows button");
  assert.deepEqual(await rows.evaluateAll(list => list.map(row => row.querySelector(".storage-hint")?.textContent ?? null)), [
    "映射 5[调用者] ← 该槽读值 x4 + 参数字 1", null, null, null, "槽 7 ← 参数字 1",
    "映射 5[调用者] ← 参数字 1", null, "映射 5[调用者] ← 该槽读值 x4 − 参数字 1",
    "瞬态映射 5[调用者] ← 该槽读值 x4 − 参数字 1", null, null, null, null
  ]);
  assert.equal(await page.locator("#formal-code").textContent(), text);
  assert.deepEqual(errors, []);
});

test("storage hints respect nested short-circuit locals, result binders and closers",
    {timeout: watchdog(25000)}, async t => {
  const {page, errors} = await outlinePage(t);
  const text = [
    'let x1 = evm.caller();',
    'let x2 = slot.mapping(5, x1);',
    'let x3 = abi.head(1);',
    'let x4 = evm.sload(x2);',
    'let x5 = 7;',
    'let x5 = @gas(3) ((x1 == 0) || @gas(10) {',
    '  let x2 = 8;',
    '  let x6 = (x3 && {',
    '    let x2 = 9;',
    '    evm.sstore(x2, x3);',
    '    (x3 != 0)',
    '  });',
    '  evm.sstore(x2, x3);',
    '  x6',
    '});',
    'evm.sstore(x2, (x4 - x3));',
    'evm.sstore(x2, x5);',
    'evm.sstore(x2, x6);',
    'let x7 = (x3 || {',
    '  let x2 = 1;',
    '};',
    'evm.sstore(x2, x3);'
  ].join("\n");
  await showOutline(page, text);
  await page.locator("#outline-toggle").click();
  await page.locator('#outline-options [data-group="write"]').click();
  const rows = page.locator("#outline-rows button");
  assert.deepEqual(await rows.evaluateAll(list => list.map(row =>
    row.querySelector(".storage-hint")?.textContent ?? null)), [
    "槽 9 ← 参数字 1", "槽 8 ← 参数字 1", "映射 5[调用者] ← 该槽读值 x4 − 参数字 1",
    null, null, null
  ]);
  assert.equal(await page.locator("#formal-code").textContent(), text);
  assert.deepEqual(errors, []);
});

test("the outline distinguishes direct short circuits, paid arms and unrelated exits",
    {timeout: watchdog(25000)}, async t => {
  const {page, errors} = await outlinePage(t);
  const text = [
    '(x1 || revert f2(buffer));',
    '@gas(1) @gas(3, memory(3, 64, 32, 0)) ((x2 == 0) && @gas(2) @gas(3) revert f3(@gas(3) x1));',
    'if ((@use(x4) - 4) < 96) { @gas(3, 3) revert hex"" };',
    '@gas(10) if (x5 != 0) {',
    '  @gas(2) revert f2(buffer)',
    '};',
    'if !(x6) {',
    '  revert f2(buffer)',
    '};',
    '((x7 && x8) || @gas(memory(3, x7, 32, 0)) revert f2(buffer));',
    'let x9 = ascii"中文 (x4 || revert f2(buffer))";',
    'if x9 {',
    '  evm.sstore(0, 1);',
    '  revert f2(buffer)',
    '};',
    'if x10 { revert hex"" } else { revert hex"" };',
    '(x11 || (x12 && revert f2(buffer)));',
    '(x13 || x14 && revert f2(buffer));',
    'revert f2(buffer)'
  ].join("\n");
  await showOutline(page, text);
  const code = page.locator("#formal-code"), rows = page.locator("#outline-rows button");
  await page.locator("#outline-toggle").click();
  await page.locator('#outline-options [data-group="fail"]').click();
  assert.match(await page.locator("#outline-note").textContent(), /语法线索/);
  assert.equal(await rows.count(), 12);
  assert.deepEqual(await rows.locator(".guard-condition").allTextContents(),
    ["x1","(x2 == 0)","((@use(x4) - 4) < 96)","(x5 != 0)","!(x6)","(x7 && x8)"]);
  assert.deepEqual(await rows.locator(".guard-direction").allTextContents(),
    ["|| 左侧为假","&& 左侧为真","if 条件为真","if 条件为真","if 条件为真","|| 左侧为假"]);
  assert.equal(await rows.nth(6).locator("code").textContent(), "revert f2(buffer)");
  await rows.first().press("ArrowDown");
  assert.equal(await rows.nth(1).getAttribute("aria-current"), "location");
  await page.locator('#outline-options [data-group="fail"]').click();
  assert.equal(await rows.nth(1).getAttribute("aria-current"), "location");
  await rows.nth(1).press("End");
  assert.equal(await rows.last().getAttribute("aria-current"), "location");
  assert.equal(await code.evaluate(el => {
    const target = CSS.highlights.get("section-target").values().next().value;
    const before = new Range();
    before.selectNodeContents(el);
    before.setEnd(target.startContainer, target.startOffset);
    return before.toString().length;
  }), text.lastIndexOf("revert"));
  await page.keyboard.press("Home");
  await page.keyboard.press("Tab");
  assert.ok(await code.evaluate(el => el === document.activeElement));
  for (const [token, context, signature] of [
    ["if", "if !(x6)", "if cond { a } else { b }"],
    ["!", "!(x6)", "!(b) → bool"],
    ["!=", "!= 0", "(a != b) → bool"],
    ["<", "< 96", "(a < b) → bool"],
    ["==", "== 0", "(a == b) → bool"],
  ]) {
    await inspectToken(page, code, token, text.indexOf(context));
    assert.equal(await page.locator("#term-signature").textContent(), signature);
    await page.keyboard.press("Escape");
  }
  for (const [op, value] of [["||","false"], ["&&","true"]]) {
    await code.evaluate((el, op) => {
      const at = el.textContent.indexOf(op);
      getSelection().setBaseAndExtent(el.firstChild, at, el.firstChild, at + 2);
    }, op);
    await page.keyboard.press("F2");
    assert.match(await page.locator("#term-summary").textContent(), /短路/);
    assert.ok((await page.locator("#term-signature").textContent()).includes(op));
    assert.match(await page.locator("#term-rule").textContent(), new RegExp(value + ".*revert.*外层 @gas.*右侧的 @gas"));
    await page.keyboard.press("Escape");
  }
  // The same glyphs inside a message are data, even when selected with F2.
  await code.evaluate(el => {
    const at = el.textContent.indexOf("||", el.textContent.indexOf('ascii"'));
    getSelection().setBaseAndExtent(el.firstChild, at, el.firstChild, at + 2);
  });
  await page.keyboard.press("F2");
  assert.ok(await page.locator("#term-card").isHidden());
  assert.equal(await code.textContent(), text);
  await page.locator('#outline-options [data-group="main"]').click();
  assert.equal(await rows.count(), 1);
  await page.locator('#outline-options [data-group="fail"]').click();
  assert.equal(await rows.locator(".guard-condition").count(), 6);
  assert.equal(await page.locator("#outline-rows [aria-current]").count(), 0);
  await page.setViewportSize({width:320, height:568});
  const small = await code.boundingBox(), box = await page.locator("#section-outline").boundingBox();
  assert.ok(box.y + box.height <= small.y + 1 && small.height > 100);
  assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
  assert.deepEqual(errors, []);
});

test("each saved reply length links its own price and bytecode in both views",
    {timeout: watchdog(30000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser);
  const api = origin + "/api/artifact";
  // Repeat the empty-reply branch, cursor/header writes and strict copy.
  // Each JUMPI skips its own copy and the JUMP skips the sentinel arm.
  const push = n => "61" + n.toString(16).padStart(4, "0");
  const copy = "60405191505f50601f19603f3d011682016040523d82523d6000602084013e";
  const empty = "5b620100009150";
  let src = "6080604052";
  for (let i = 0; i < 6; i++) {
    src += "5f".repeat(7) + "f1503d8060008114";
    const sentinel = (src.length + copy.length) / 2 + 8;
    src += push(sentinel) + "57" + copy + push(sentinel + empty.length / 2) + "56" + empty + "5b5050";
  }
  const response = page.waitForResponse(api);
  await page.goto(origin + "/decompiler?source=0x" + src + "00");
  const {artifact} = await (await response).json();
  const code = page.locator("#formal-code"), f = artifact.formal;
  await code.waitFor();
  const def = f.certificate.functions.find(d => f.reading.startsWith("if (x0 == 0) {", d.body.readingStart));
  assert.ok(def && def.calls.length >= 3);
  assert.match(await page.locator("#section-f" + def.id).textContent(), /保存返回数据 .*偏移为 0x10000/);
  const samples = artifact.mapping.filter(m => m.role === "value" && f.certificate.rows[m.step].opcode === 0x3d &&
    def.body.start <= m.start && m.end <= def.body.end);
  assert.equal(samples.length, def.calls.length * 3);
  const first = samples.slice(0, 3);
  assert.equal(new Set(first.map(m => m.readingStart)).size, 3);
  const occurrence = id => code.locator('[data-occurrence="' + id + '"]');
  for (const m of first) assert.equal(await occurrence(m.id).textContent(), "x0");
  await page.locator("#toggle-gas").click();
  for (const m of first) {
    assert.equal(await occurrence(m.id).textContent(), "x0");
    const fee = occurrence(m.step + ".resource");
    assert.equal(await fee.textContent(), "2");
    await fee.click();
    assert.ok((await page.locator("#origin-links").textContent()).includes("PC " + f.certificate.rows[m.step].pc + " "));
  }
  const reject = async (alter, conflict) => {
    const changed = structuredClone(artifact);
    alter(changed);
    await page.route(api, route => route.fulfill({json:{analysisMs:1,artifact:changed}}), {times:1});
    await page.reload();
    await page.locator("#artifact-progress").filter({hasText:conflict}).waitFor();
    assert.ok(await page.locator("#artifact-result").isHidden());
  };
  await reject(({formal}) => {
    formal.text = f.text.replace(/reply_range\(3, x9, 0, x[08], 3\)/, "reply_range(3, x9, 0, x7, 3)");
  }, "函数声明、调用位置与正文不一致");
  await reject(({formal, mapping}) => {
    const fee = mapping.find(m => m.id === first[1].step + ".resource");
    formal.text = f.text.slice(0, fee.start) + "3" + f.text.slice(fee.end);
  }, "函数声明、调用位置与正文不一致");
  await reject(({mapping}) => {
    const fee = mapping.find(m => m.id === first[2].step + ".resource");
    fee.readingStart = first[1].readingStart;
    fee.readingEnd = first[1].readingEnd;
  }, "资源检查点与证书行不一致");
  await reject(({mapping}) => {
    const value = mapping.find(m => m.id === first[2].id);
    const {start, end, readingStart, readingEnd} = first[0];
    Object.assign(value, {start, end, readingStart, readingEnd});
  }, "资源检查点与证书行不一致");
});

test("shared reply slices and nested decisions keep distinct caller locations",
    {timeout: watchdog(30000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport:{width:1180, height:780}});
  const errors = [];
  page.on("pageerror", err => errors.push(err.message));
  const api = origin + "/api/artifact";
  const code = page.locator("#formal-code"), menu = page.locator("#section-select");
  const actions = page.locator("#section-jump");
  const selected = () => page.evaluate(() => CSS.highlights.get("section-target").values().next().value.toString());
  for (const [file, label, count] of [["decisions","条件选择",12], ["replies","转发调用返回数据",10]]) {
    const input = (await readFile(core + "Tests/Fixtures/shared-" + file + ".hex", "utf8")).trim();
    const response = page.waitForResponse(api);
    await page.goto(origin + "/decompiler?source=0x" + input);
    const {artifact} = await (await response).json();
    await code.waitFor();
    assert.equal(await code.textContent(), artifact.formal.reading);
    const opt = menu.locator("option").filter({hasText:label}).first();
    const name = await opt.getAttribute("value");
    await menu.selectOption(name);
    assert.equal(await actions.locator("option").count(), count + 1);
    if (file === "replies") assert.match(await code.textContent(), /slice\(x1, 0, x0\)/);
    else assert.match(await code.textContent(), /if \(x1 != 0\)[^]*let x4 = if \(x3 != 0\)/);
    await page.locator("#toggle-gas").click();
    if (file === "replies") assert.match(await code.textContent(), /reply_range\(3, 0, 0, x0, 3\)/);
    else assert.match(await code.textContent(), /memory\(3, x2, 32, 0\)/);
    const def = artifact.formal.certificate.functions.find(f => "f" + f.id === name);
    await actions.selectOption(String(count - 1));
    const last = def.calls.at(-1);
    assert.equal(await selected(), artifact.formal.text.slice(last.start, last.end));
    if (file === "replies") {
      const edit = s => s.replace("slice(x1, 0, x0)", "slice(x1, 1, x0)");
      artifact.formal.reading = edit(artifact.formal.reading);
      artifact.formal.text = edit(artifact.formal.text);
      await page.route(api, route => route.fulfill({json:{analysisMs:1,artifact}}), {times:1});
      await page.reload();
      await page.locator("#artifact-progress").filter({hasText:"函数声明、调用位置与正文不一致"}).waitFor();
      assert.ok(await page.locator("#artifact-result").isHidden());
    }
  }
  assert.deepEqual(errors, []);
});

test("scalar helpers keep the first argument's fees and reject a renamed parameter",
    {timeout: watchdog(30000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport:{width:1100, height:740}});
  const errors = [];
  page.on("pageerror", err => errors.push(err.message));
  const api = origin + "/api/artifact";
  const input = (await readFile(core + "Tests/Fixtures/shared-scalars.hex", "utf8")).trim();
  const pending = page.waitForResponse(api);
  await page.goto(origin + "/decompiler?source=0x" + input);
  const {artifact} = await (await pending).json();
  const code = page.locator("#formal-code");
  await code.waitFor();
  const f = artifact.formal;
  assert.equal(await code.textContent(), f.reading);
  assert.ok(f.reading.startsWith("fn f0(x0: uint256) -> (uint256*4) {"));
  const point = await termPoint(code, "uint256*4");
  await page.mouse.move(point.x, point.y);
  await checkRepeatedTypeHelp(page, 4);
  await page.keyboard.press("Escape");
  assert.ok(!f.reading.includes("buffer"));
  const [def] = f.certificate.functions;
  assert.equal(def.calls.length, 12);
  const actions = page.locator("#section-jump");
  // The same lexical token occurs 72 times. Pick the second one and
  // check the actual range, then switch projections without losing the filter.
  await page.setViewportSize({width:390, height:830});
  const outline = page.locator("#section-outline");
  const rows = outline.locator("#outline-rows button");
  await page.locator("#outline-toggle").click();
  await outline.locator('button[data-group="write"]').click();
  assert.equal(await rows.count(), 72);
  assert.ok(await outline.evaluate(box => box.scrollWidth <= box.clientWidth + 1));
  assert.ok(await page.locator("#section-nav").evaluate(nav => nav.scrollWidth <= nav.clientWidth + 1));
  assert.equal(await outline.locator('button[aria-pressed="true"]').textContent(), "写入 72");
  const findMark = () => page.evaluate(() => {
    const target = CSS.highlights.get("section-target").values().next().value;
    const start = document.createRange();
    start.selectNodeContents(document.querySelector("#formal-code"));
    start.setEnd(target.startContainer, target.startOffset);
    return [target.toString(), start.toString().length];
  });
  for (const view of ["reading","text"]) {
    if (view === "text") await page.locator("#toggle-gas").click();
    const expected = f[view].indexOf("evm.sstore(1,");
    assert.ok(expected > 0);
    await rows.nth(1).click();
    assert.deepEqual(await findMark(), ["evm.sstore(", expected]);
    assert.equal(await rows.nth(1).getAttribute("aria-current"), "location");
    assert.equal(await code.textContent(), f[view]);
  }
  await page.locator("#toggle-gas").click();
  await page.locator("#outline-toggle").click();
  assert.ok(await outline.isHidden());
  for (const [i, gas] of [[0,false], [11,true]]) {
    await page.locator("#section-select").selectOption("f0");
    if (gas) await page.locator("#toggle-gas").click();
    await actions.selectOption(String(i));
    const call = def.calls[i];
    const expected = gas ? f.text.slice(call.start, call.end) : f.reading.slice(call.readingStart, call.readingEnd);
    const selected = await page.evaluate(() => CSS.highlights.get("section-target").values().next().value.toString());
    assert.equal(selected, expected);
    assert.match(selected, gas ? /^f0\(@gas\(3, 3, 3\) x\d+\)$/ : /^f0\(x0\)$/);
    const localStart = await code.evaluate(pane => {
      const marked = CSS.highlights.get("section-target").values().next().value;
      const prefix = new Range();
      prefix.selectNodeContents(pane);
      prefix.setEnd(marked.startContainer, marked.startOffset);
      return prefix.toString().length;
    });
    await inspectToken(page, code, "f0", localStart);
    assert.equal(await page.locator("#term-sample-label").textContent(),
      gas ? "形参 ← 本次实参 · 省略前置计费" : "形参 ← 本次实参");
    const local = gas ? "x132" : "x0", binding = "x0: uint256 ← " + local;
    assert.equal(await page.locator("#term-example").textContent(), binding);
    await page.getByRole("button", {name:"跟踪引用 " + local, exact:true}).click();
    assert.equal(await page.locator("#term-example").textContent(), gas ?
      "let x132 = @gas(3) evm.calldataload(48);" : "let x0 = abi.head(0);");
    await page.getByRole("button", {name:"回到上一层 f0", exact:true}).click();
    assert.equal(await page.locator("#term-example").textContent(), binding);
    await page.keyboard.press("Escape");
    await page.evaluate(() => getSelection().removeAllRanges());
  }
  for (const view of ["text","reading"]) f[view] = f[view].replace("f0(x0:", "f0(x1:");
  await page.route(api, route => route.fulfill({json:{analysisMs:1,artifact}}), {times:1});
  await page.reload();
  await page.locator("#artifact-progress").filter({hasText:"函数声明、调用位置与正文不一致"}).waitFor();
  assert.ok(await page.locator("#artifact-result").isHidden());
  assert.deepEqual(errors, []);
});

test("shared conditions follow the actual boolean result in both projections",
    {timeout: watchdog(30000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport:{width:390, height:830}});
  const errors = [];
  page.on("pageerror", err => errors.push(err.message));
  // Each STATICCALL returns a flag. The shared function selects a
  // memory word or zero. In the second image the first arm is inverted.
  for (const inverted of [false, true]) {
    const target = n => "61" + n.toString(16).padStart(4, "0");
    let input = "";
    for (let i = 0; i < 18; i++) {
      input += "602060805f5f60045afa" + (inverted ? "15" : "");
      const first = inverted ? "608051" : "5f";
      const second = inverted ? "5f" : "608051";
      const yes = input.length / 2 + 8 + first.length / 2;
      input += target(yes) + "57" + first + target(yes + 1 + second.length / 2) + "565b" + second + "5b";
      input += "60" + i.toString(16).padStart(2, "0") + "55";
    }
    const response = page.waitForResponse(origin + "/api/artifact");
    await page.goto(origin + "/decompiler?source=0x" + input + "00");
    const {artifact} = await (await response).json();
    const f = artifact.formal, code = page.locator("#formal-code");
    await code.waitFor();
    const [def] = f.certificate.functions;
    assert.equal(def.calls.length, 18);
    assert.ok(f.reading.startsWith("fn f0(x0: bytes, x1: bool) -> uint256 {"));
    assert.ok(!f.text.includes("bool.word("));
    const use = def.calls[1];
    const call = Buffer.from(f.reading).subarray(use.readingStart, use.readingEnd).toString();
    const [,flag] = /^f0\(buffer, (x\d+)\)$/.exec(call);
    for (const full of [false,true]) {
      if (full) await page.locator("#toggle-gas").click();
      const shown = full ? f.text : f.reading;
      assert.equal(await code.textContent(), shown);
      const start = Buffer.from(shown).subarray(0, full ? use.start : use.readingStart).toString().length;
      await inspectToken(page, code, "f0", start);
      assert.equal(await page.locator("#term-example").textContent(),
        "x0: bytes ← buffer\nx1: bool ← " + flag + " · 分支条件");
      assert.ok((await page.locator("#term-rule").textContent()).includes(
        "当 " + flag + " 为 " + !inverted + " 时执行第一个分支"));
      await page.getByRole("button", {name:"跟踪引用 " + flag, exact:true}).click();
      const declaration = await page.locator("#term-example").textContent();
      assert.ok(declaration.startsWith("let (" + flag + ", _) = ") && declaration.includes("evm.staticcall_into("));
      await page.keyboard.press("Escape");
      await page.evaluate(() => getSelection().removeAllRanges());
    }
  }
  assert.deepEqual(errors, []);
});

test("word reads keep each constant or local offset in its own paid call",
    {timeout: watchdog(30000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport:{width:390, height:830}});
  const errors = [];
  page.on("pageerror", err => errors.push(err.message));
  // Keep the scalar helpers and append a mixed family of word reads
  // from the copied input. Consecutive offsets differ in the same block.
  const prefix = (await readFile(core + "Tests/Fixtures/shared-scalars.hex", "utf8")).trim();
  assert.ok(prefix.endsWith("00"));
  let input = prefix.slice(0, -2) + "365f5f375f35";
  const push = offset => "61" + offset.toString(16).padStart(4, "0");
  for (let n = 96; n < 736; n += 64) input += push(n) + "51" + push(n + 32) + "5180558055";
  for (let n = 736; n < 2784; n += 32) input += push(n + 4) + "358051" + push(n) + "51805555";
  input += "5000";
  const api = origin + "/api/artifact";
  const response = page.waitForResponse(api);
  await page.goto(origin + "/decompiler?source=0x" + input);
  const {artifact} = await (await response).json();
  const code = page.locator("#formal-code"), f = artifact.formal;
  await code.waitFor();
  const read = Buffer.from(f.reading), text = Buffer.from(f.text);
  const def = f.certificate.functions.find(({body:b}) =>
    read.subarray(b.readingStart,b.readingEnd).toString() === "unpack_bytes<uint256>(slice_zero_padded(x0, x1, 32))");
  assert.ok(def);
  const name = "f" + def.id;
  const offsets = def.calls.map(c => {
    const call = read.subarray(c.readingStart,c.readingEnd).toString();
    const offset = call.split(", ")[1].slice(0, -1);
    assert.equal(call, name + "(buffer, " + offset + ")");
    assert.equal(text.subarray(c.start,c.end).toString(),
      name + "(@gas(3, memory(3, " + offset + ", 32, 0)) buffer, " + offset + ")");
    return offset;
  });
  assert.deepEqual(offsets.filter(v => !v.startsWith("x")), Array.from({length:84}, (_,i) => String(96 + 32*i)));
  assert.equal(offsets.length, 148);
  for (const full of [false, true]) {
    if (full) await page.locator("#toggle-gas").click();
    assert.equal(await code.textContent(), full ? f.text : f.reading);
    for (const index of [0, 1, offsets.findIndex(v => v.startsWith("x"))]) {
      const offset = offsets[index], c = def.calls[index];
      const at = full ? text.subarray(0,c.start) : read.subarray(0,c.readingStart);
      await inspectToken(page, code, name, at.toString().length);
      assert.equal(await page.locator("#term-example").textContent(),
        "x0: bytes ← buffer · 缓冲区\nx1: uint256 ← " + offset + " · 字节偏移");
      const rule = await page.locator("#term-rule").textContent();
      assert.ok(rule.includes("字节偏移 " + offset) && rule.includes("32 字节") && rule.includes("右侧补零"));
      if (!offset.startsWith("x")) assert.ok(rule.includes("到 " + (Number(offset) + 31) + "，"));
      await page.keyboard.press("Escape");
      await page.evaluate(() => getSelection().removeAllRanges());
    }
  }
  // An unrelated function with the same header cannot take numeric
  // operands. Keep all the UTF-8 ranges and both projections aligned.
  for (const [from,to] of [["slice_zero_padded(x0, x1, 32)", "slice_zero_padded(x0, x1, 31)"],
                          ["buffer, 96)", "buffer, 09)"]]) {
    const changed = structuredClone(artifact);
    for (const k of ["text","reading"]) {
      changed.formal[k] = f[k].replace(from,to);
      assert.notEqual(changed.formal[k], f[k]);
    }
    await page.route(api, route => route.fulfill({json:{analysisMs:1,artifact:changed}}), {times:1});
    await page.reload();
    await page.locator("#artifact-progress").filter({hasText:"函数声明、调用位置与正文不一致"}).waitFor();
    assert.ok(await page.locator("#artifact-result").isHidden());
  }
  assert.deepEqual(errors, []);
});

function dynamicReadExample() {
  const head = i => "61" + (4 + 32*i).toString(16).padStart(4, "0") + "35";
  let code = "365f5f37";
  for (let i = 0; i < 16; i++)
    code += head(2*i) + head(2*i+1) + "81519051818155805580558055";
  return code + "00";
}

function repeatedOffsetsExample() {
  // Read the cursor before branching. Each error has a different
  // payload and advances in 32-byte increments after its selector.
  const push = n => "61" + n.toString(16).padStart(4, "0");
  let code = "365f5f37";
  for (let i = 0; i < 9; i++) {
    const word = (65 + i).toString(16).repeat(32);
    const fail = "62461bcd60e51b815260206004820152604060248201527f" + word +
      "60448201527f" + word + "6064820152608490fd";
    code += "604051" + push(4 + 32*i) + "35";
    code += push((code.length + fail.length) / 2 + 4) + "57" + fail + "5b50";
  }
  return code + "00";
}

test("fully inlined increments keep the priced cursor at every word",
    {timeout:watchdog(30000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport:{width:390, height:830}});
  const api = origin + "/api/artifact", response = page.waitForResponse(api);
  await page.goto(origin + "/decompiler?source=0x" + repeatedOffsetsExample());
  const {artifact} = await (await response).json();
  const f = artifact.formal, code = page.locator("#formal-code");
  const read = Buffer.from(f.reading), text = Buffer.from(f.text);
  const def = f.certificate.functions.find(v => v.calls.length === 9);
  const name = "f" + def.id;
  assert.equal(read.subarray(def.body.readingStart, def.body.readingEnd).toString(), "((((x0 + 4) + 32) + 32) + 32)");
  const body = text.subarray(def.body.start, def.body.end).toString();
  for (const i of [1, 2, 3]) {
    const price = "memory(3, x" + i + ", 32, 0)";
    assert.equal(body.split(price).length, 2);
    const pos = def.body.start + body.indexOf(price);
    const hits = artifact.mapping.filter(m => m.start === pos && m.role === "resource");
    assert.equal(hits.length, 9);
    assert.ok(hits.every(h => f.certificate.rows[h.step].opcode === 0x52));
  }
  await code.waitFor();
  const use = def.calls[0];
  assert.equal(read.subarray(use.readingStart, use.readingEnd).toString(), name + "(x1)");
  for (const full of [false, true]) {
    if (full) await page.locator("#toggle-gas").click();
    assert.equal(await code.textContent(), full ? f.text : f.reading);
    const before = full ? text.subarray(0, use.start) : read.subarray(0, use.readingStart);
    await inspectToken(page, code, name, before.toString().length);
    const rule = await page.locator("#term-rule").textContent();
    assert.ok(rule.includes("4、32、32、32") && rule.includes("x1 + 100") && rule.includes("256 位回绕"));
    await page.keyboard.press("Escape");
    await page.evaluate(() => getSelection().removeAllRanges());
  }
  // Alter only the charged offset. The collapsed arithmetic still reads the same.
  const changed = structuredClone(artifact);
  changed.formal.text = f.text.replace("memory(3, x2, 32, 0)", "memory(3, x1, 32, 0)");
  assert.notEqual(changed.formal.text, f.text);
  await page.route(api, route => route.fulfill({json:{analysisMs:1, artifact:changed}}), {times:1});
  await page.reload();
  await page.locator("#artifact-progress").filter({hasText:"函数声明、调用位置与正文不一致"}).waitFor();
  assert.ok(await page.locator("#artifact-result").isHidden());
});

test("two local memory addresses remain distinct across a shared call",
    {timeout:watchdog(30000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport:{width:390, height:830}});
  const api = origin + "/api/artifact", response = page.waitForResponse(api);
  await page.goto(origin + "/decompiler?source=0x" + dynamicReadExample());
  const {artifact} = await (await response).json();
  const f = artifact.formal, code = page.locator("#formal-code");
  await code.waitFor();
  const read = Buffer.from(f.reading), text = Buffer.from(f.text);
  const def = f.certificate.functions.find(v => v.calls.length === 16);
  const name = "f" + def.id;
  for (const full of [false, true]) {
    if (full) await page.locator("#toggle-gas").click();
    assert.equal(await code.textContent(), full ? f.text : f.reading);
    for (const use of [def.calls[0], def.calls.at(-1)]) {
      const printed = read.subarray(use.readingStart, use.readingEnd).toString();
      const [, a, b] = /^f\d+\(buffer, (x\d+), (x\d+)\)$/.exec(printed);
      assert.notEqual(a,b);
      assert.ok(text.subarray(use.start, use.end).toString().includes("memory(3, " + a + ", 32, 0)"));
      const before = full ? text.subarray(0, use.start) : read.subarray(0, use.readingStart);
      await inspectToken(page, code, name, before.toString().length);
      const rule = await page.locator("#term-rule").textContent();
      assert.ok(rule.includes("先从 " + a + " 读取，再从 " + b + " 读取") && !rule.includes("NaN"));
      await page.keyboard.press("Escape");
      await page.evaluate(() => getSelection().removeAllRanges());
    }
  }
  const changed = structuredClone(artifact);
  const first = def.calls[0];
  const call = text.subarray(first.start, first.end).toString();
  const replacement = call.replace("memory(3, x1, 32, 0)", "memory(3, x2, 32, 0)");
  assert.notEqual(call, replacement);
  changed.formal.text = f.text.replace(call, replacement);
  await page.route(api, route => route.fulfill({json:{analysisMs:1, artifact:changed}}), {times:1});
  await page.reload();
  await page.locator("#artifact-progress").filter({hasText:"函数声明、调用位置与正文不一致"}).waitFor();
  assert.ok(await page.locator("#artifact-result").isHidden());
});

test("an internal call returns to its containing declaration across gas views",
    {timeout:watchdog(60000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser);
  const errors = [];
  page.on("pageerror", err => errors.push(err.message));
  await page.goto(origin + "/decompiler?example=router02");
  const code = page.locator("#formal-code"), scope = page.locator("#section-select");
  await code.waitFor();
  const pending = page.waitForEvent("download");
  await page.locator("#download-json").click();
  const artifact = JSON.parse(await readFile(await (await pending).path(), "utf8"));
  const f = artifact.formal, defs = f.certificate.functions;
  const parent = use => defs.find(d => d.body.start <= use.start && use.end <= d.body.end);
  const inner = defs.find(d => d.calls.some(parent));
  assert.ok(inner);
  const i = inner.calls.findIndex(parent), use = inner.calls[i], outer = parent(use);
  const first = "f" + inner.id, second = "f" + outer.id;
  assert.ok(inner.id < outer.id && outer.calls.length >= 4);
  const call = first + "(x0, x1, x2)";
  assert.equal(Buffer.from(f.reading).subarray(use.readingStart, use.readingEnd).toString(), call);
  assert.equal(Buffer.from(f.text).subarray(use.start, use.end).toString(), call);
  const range = {
    start:Buffer.from(f.text).lastIndexOf("fn " + second + "(", outer.body.start),
    readingStart:Buffer.from(f.reading).lastIndexOf("fn " + second + "(", outer.body.readingStart)
  };
  assert.ok(range.start > 0 && range.readingStart > 0);
  if (!await scope.isVisible()) await page.locator("#toggle-sections").click();
  await scope.selectOption(first);
  const jump = page.locator("#section-jump");
  const target = jump.locator('optgroup[label="回到调用点"] option').nth(i);
  assert.ok((await target.textContent()).includes(second + " · 先调用 " + first));
  await jump.selectOption(await target.getAttribute("value"));
  assert.equal(await scope.inputValue(), second);
  assert.ok((await code.textContent()).startsWith("fn " + second + "("));
  await checkCallAcrossGas(page, f, use, range);
  const before = excerpt(f.reading, range.readingStart, use.readingStart);
  await inspectToken(page, code, first, before.length);
  const rule = await page.locator("#term-rule").textContent();
  assert.ok(rule.includes(second + " 的第一条语句") && rule.includes("按本次调用的参数计费"));
  await page.keyboard.press("Escape");
  await page.evaluate(() => getSelection().removeAllRanges());
  await page.locator("#section-back").click();
  assert.equal(await scope.inputValue(), first);
  assert.deepEqual(errors, []);
});

test("two declarations can be the only callers of a shared memory helper",
    {timeout: watchdog(30000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser);
  const errors = [];
  page.on("pageerror", e => errors.push(e.message));
  // The consumers double or square two successive offsets. Their
  // common prefix is now called only inside the two declarations.
  const prefix = "5851800151800251800151808052";
  const round = op => prefix + "80" + op + "5180" + op + "518080525852";
  const src = "0x365f52" + (round("01") + round("02")).repeat(5) + "595ff3";
  const api = origin + "/api/artifact";
  const response = page.waitForResponse(api);
  await page.goto(origin + "/decompiler?source=" + src);
  const {artifact} = await (await response).json();
  const code = page.locator("#formal-code"), scope = page.locator("#section-select");
  const formal = artifact.formal, defs = formal.certificate.functions;
  assert.equal(artifact.source, src);
  assert.deepEqual(defs.map(d => d.calls.length), [2, 5, 5]);
  await code.waitFor();
  if (!await scope.isVisible()) await page.locator("#toggle-sections").click();
  await scope.selectOption("f0");
  const jump = page.locator("#section-jump");
  for (const [i, use] of defs[0].calls.entries()) {
    const owner = defs[i + 1], name = "f" + owner.id;
    assert.ok(owner.body.start <= use.start && use.end <= owner.body.end);
    const range = {
      start:formal.text.lastIndexOf("fn " + name + "(", owner.body.start),
      readingStart:formal.reading.lastIndexOf("fn " + name + "(", owner.body.readingStart)
    };
    const target = jump.locator('optgroup[label="回到调用点"] option').nth(i);
    assert.ok((await target.textContent()).includes(name + " · 先调用 f0"));
    await jump.selectOption(await target.getAttribute("value"));
    assert.equal(await scope.inputValue(), name);
    await checkCallAcrossGas(page, formal, use, range);
    await page.locator("#section-back").click();
    assert.equal(await scope.inputValue(), "f0");
  }
  // A second copy of the same coordinates cannot cover the other owner.
  const bad = structuredClone(artifact);
  const calls = bad.formal.certificate.functions[0].calls;
  calls[1] = {...calls[0]};
  await page.route(api, route => route.fulfill({json:{analysisMs:1, artifact:bad}}), {times:1});
  await page.reload();
  await page.locator("#artifact-progress").filter({hasText:"函数声明、调用位置与正文不一致"}).waitFor();
  assert.ok(await page.locator("#artifact-result").isHidden());
  assert.deepEqual(errors, []);
});

test("an image update shifts the word returned alongside the bytes",
    {timeout: watchdog(30000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser);
  const api = origin + "/api/artifact", code = page.locator("#formal-code");
  let src = "335f52";
  for (let i = 0; i < 7; i++) {
    src += "60" + (45 + i).toString(16) + "5f35";
    src += "806020526003018060405260040180606052600501806080526006018060a0526007018060c052";
    src += "60" + (67 + i).toString(16) + "1d81525060a05fa0";
  }
  const response = page.waitForResponse(api);
  await page.goto(origin + "/decompiler?source=0x" + src + "00");
  const {artifact} = await (await response).json();
  const f = artifact.formal, shift = "evm.sar(67, x6)";
  assert.ok(f.reading.includes("let (x6, x4) = f0(buffer, x1);\nbuffer = overlay(x4, 45, pack_bytes<uint256>(" + shift + "));"));
  const loc = artifact.mapping.find(m => m.role === "value" && f.text.slice(m.start, m.end) === shift);
  assert.equal(f.certificate.rows[loc.step].opcode, 0x1d);
  await code.waitFor();
  for (const full of [false, true]) {
    if (full) await page.locator("#toggle-gas").click();
    assert.equal(await code.textContent(), full ? f.text : f.reading);
    assert.equal(await code.locator('[data-occurrence="' + loc.id + '"]').textContent(), shift);
  }
  // Keep the spelling in sync across both projections. Neither a new
  // amount nor a different in-scope word is justified by the source.
  for (const [after, conflict] of [["evm.sar(68, x6)", "移位写入、费用与来源位置不一致"],
      ["evm.sar(67, x1)", "函数声明、调用位置与正文不一致"]]) {
    const bad = structuredClone(artifact);
    for (const key of ["text", "reading"]) bad.formal[key] = f[key].replace(shift, after);
    await page.route(api, route => route.fulfill({json:{analysisMs:1, artifact:bad}}), {times:1});
    await page.reload();
    await page.locator("#artifact-progress").filter({hasText:conflict}).waitFor();
    assert.ok(await page.locator("#artifact-result").isHidden());
  }
});

test("an image update retains the paid arithmetic in a copy source or stored word",
    {timeout: watchdog(45000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath:process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser), errors = [];
  page.on("pageerror", err => errors.push(err.message));
  const api = origin + "/api/artifact", code = page.locator("#formal-code");
  // The helper returns a word and an image. CALLDATACOPY consumes
  // the word in an offset. MSTORE consumes it with a negative addend
  // or after a paid store and load of that very word in the helper.
  for (const example of ["copy", "minus", "reload"]) {
    const copy = example === "copy", reload = example === "reload";
    let src = "335f52";
    for (let i = 0; i < 7; i++) {
      src += (copy ? "6010" : "") + "60" + (45 + i).toString(16) + "5f35";
      src += "806020526003018060405260040180606052600501806080526006018060a0526007018060c052";
      if (reload) src += "604052604051";
      const consumer = copy ? "019037" : reload ? "01815250" : "1901815250";
      src += "60" + (67 + i).toString(16) + consumer + "60a05fa0";
    }
    const response = page.waitForResponse(api);
    await page.goto(origin + "/decompiler?source=0x" + src + "00");
    const {artifact} = await (await response).json();
    const f = artifact.formal, expr = copy || reload ? "(67 + x6)" : "(x6 - 68)";
    const rhs = copy ? "slice_zero_padded(evm.calldata(), " + expr + ", 16)" : "pack_bytes<uint256>(" + expr + ")";
    const target = "buffer = overlay(x4, 45, " + rhs + ")";
    const loc = artifact.mapping.find(m => m.role === "value" && f.text.slice(m.start, m.end) === expr);
    const write = artifact.mapping.find(m => m.role === "statement" && f.text.slice(m.start, m.end) === target);
    assert.ok(loc && write && loc.step < write.step);
    assert.equal(f.certificate.rows[loc.step].opcode, 1);
    assert.equal(f.certificate.rows[write.step].opcode, copy ? 0x37 : 0x52);
    await code.waitFor();
    for (const full of [false, true]) {
      if (full) await page.locator("#toggle-gas").click();
      assert.equal(await code.textContent(), full ? f.text : f.reading);
      assert.equal(await code.locator('[data-occurrence="' + loc.id + '"]').textContent(), expr);
    }
    const reject = async (alter, conflict) => {
      const bad = structuredClone(artifact);
      alter(bad);
      await page.route(api, route => route.fulfill({json:{analysisMs:1, artifact:bad}}), {times:1});
      await page.reload();
      await page.locator("#artifact-progress").filter({hasText:conflict}).waitFor();
      assert.ok(await page.locator("#artifact-result").isHidden());
    };
    const misplaced = "缓冲区写入、费用与来源位置不一致";
    for (const wrong of [expr.replace(/6[78]/, "69"), expr.replace("x6", "x1"), expr.replace(/6[78]/, "x1")]) {
      await reject(({formal}) => {
        for (const key of ["reading","text"]) formal[key] = formal[key].replace(expr, wrong);
      }, misplaced);
    }
    if (reload) {
      const links = [loc.step - 4, loc.step - 2].map(step =>
        artifact.mapping.find(m => m.role === "resource" && m.step === step));
      assert.deepEqual(links.map(m => f.certificate.rows[m.step].opcode), [0x52, 0x51]);
      await reject(({formal}) => {
        for (const {start, end} of links) {
          assert.equal(formal.text.slice(start, end), "memory(3, 64, 32, 0)");
          formal.text = formal.text.slice(0, start) + "memory(3, 65, 32, 0)" + formal.text.slice(end);
        }
      }, misplaced);
    }
    await reject(({mapping}) => mapping.splice(artifact.mapping.indexOf(loc), 1), misplaced);
    await reject(({formal}) => {
      const fee = copy ? "memory(3, 45, 16, 3)" : "memory(3, 45, 32, 0)";
      formal.text = formal.text.replace(fee, fee.replace("45", "46"));
      assert.notEqual(formal.text, f.text);
    }, "函数声明、调用位置与正文不一致");
  }
  assert.deepEqual(errors, []);
});

test("a paid helper takes the preceding byte result and installs its own image",
    {timeout: watchdog(45000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser);
  const api = origin + "/api/artifact";
  const code = page.locator("#formal-code");
  // Write three words then copy forward. Keeping a cursor live changes
  // the copy result from a single image to a tuple ending in that image.
  const push = n => "61" + n.toString(16).padStart(4, "0");
  for (const post of ["505050", "5f555050", "37", "5250", "5e"]) {
    const live = post === "5f555050";
    let src = "335f52";
    for (let i = 0; i < 3; i++) {
      src += "3460105f35806020526003018060405260040180606052600501";
      const start = src.length / 2;
      const tail = "5780518252602090019060200190916020900391" + push(start) + "56";
      src += "5b60208310" + push(start + 8 + tail.length / 2) + tail + "5b" + post;
    }
    const response = page.waitForResponse(api);
    await page.goto(origin + "/decompiler?source=0x" + src + "60405ff3");
    const {artifact} = await (await response).json();
    const f = artifact.formal;
    assert.deepEqual(f.certificate.functions.map(d => d.calls.length), [3, 3]);
    const call = f.certificate.functions[1].calls[0];
    const inputs = page.locator("#term-inputs button");
    await code.waitFor();
    for (const full of [false, true]) {
      if (full) await page.locator("#toggle-gas").click();
      const source = full ? f.text : f.reading;
      const at = full ? call.start : call.readingStart;
      assert.equal(await code.textContent(), source);
      assert.equal(source.slice(at, full ? call.end : call.readingEnd),
        "f1(" + (full ? "@gas(3, 3) " : "") + "x3, (5 + x4), 16, x1)");
      await inspectToken(page, code, "f1", at);
      assert.match(await page.locator("#term-rule").textContent(), /x3 是上一条 f0 调用返回的缓冲区/);
      assert.match(await page.locator("#term-example").textContent(), /^x0: bytes ← x3 · 输入缓冲区/);
      assert.deepEqual(await inputs.allTextContents(), ["x3", "x4", "x1"]);
      await inputs.first().click();
      assert.match(await page.locator("#term-example").textContent(), /^let \(x4, x3\) = f0\(/);
      await page.keyboard.press("Escape");
      await page.evaluate(() => getSelection().removeAllRanges());
    }
    const reject = async (alter, conflict) => {
      const bad = structuredClone(artifact);
      alter(bad);
      await page.route(api, route => route.fulfill({json:{analysisMs:1, artifact:bad}}), {times:1});
      await page.reload();
      await page.locator("#artifact-progress").filter({hasText:conflict}).waitFor();
      assert.ok(await page.locator("#artifact-result").isHidden());
    };
    if (post === "37" || post === "5250" || post === "5e") {
      // CALLDATACOPY and MSTORE use the returned image directly. MCOPY
      // also reads it, so it must keep the installation before the read.
      const keep = post === "5e";
      const value = post === "5250" ? "pack_bytes<uint256>(x7)" :
        "slice_zero_padded(" + (keep ? "buffer" : "evm.calldata()") + ", x7, x8)";
      const statement = "buffer = overlay(" + (keep ? "buffer" : "x5") + ", x6, " + value + ")";
      const gap = keep ? ";\nbuffer = x5;\n" : ";\n";
      const fee = keep ? "ranges(3, x6, x7, x8, 3)" : post === "37" ? "memory(3, x6, x8, 3)" : "memory(3, x6, 32, 0)";
      assert.ok(f.reading.startsWith(gap + statement + ";", call.readingEnd));
      assert.ok(f.text.startsWith(gap + "@gas(1, " + fee + ") " + statement + ";", call.end));
      const i = artifact.mapping.findIndex(m => m.role === "statement" && m.readingStart === call.readingEnd + gap.length);
      assert.ok(i >= 0);
      const loc = artifact.mapping[i];
      assert.equal(f.certificate.rows[loc.step].opcode, Number.parseInt(post.slice(0, 2), 16));
      assert.equal(await code.locator('[data-occurrence="' + loc.id + '"]').textContent(), statement);
      if (keep) continue;
      await reject(({formal}) => {
        for (const view of ["reading", "text"])
          formal[view] = formal[view].replace(statement, statement.replace("x5", "x4"));
      }, "函数声明、调用位置与正文不一致");
      await reject(({formal}) => {
        formal.text = f.text.replace(fee, fee.replace("x6", "x7"));
      }, "函数声明、调用位置与正文不一致");
      await reject(({mapping}) => mapping.splice(i, 1), "缓冲区写入、费用与来源位置不一致");
      continue;
    }
    // The final price on f0 belongs to its first store in the declaration.
    if (!live) await reject(({formal}) => {
      formal.text = f.text.replace("f0(@gas(3, 3, memory(3, 32,", "f0(@gas(3, 3, memory(3, 33,");
      assert.notEqual(formal.text, f.text);
    }, "资源检查点与证书行不一致");
    // Keep all coordinates intact. The preceding word is not an image.
    await reject(({formal}) => {
      for (const view of ["text", "reading"]) {
        const before = live ? "buffer = x5;" : "x3, (5 + x4)";
        const after = live ? "buffer = x6;" : "x4, (5 + x4)";
        assert.ok(formal[view].includes(before));
        formal[view] = formal[view].replace(before, after);
      }
    }, "函数声明、调用位置与正文不一致");
    await reject(({mapping}) => {
      const i = mapping.findIndex(m => m.role === "resource" && call.start < m.start && m.end < call.end);
      assert.ok(i >= 0);
      if (live) mapping.splice(i, 1);
      else mapping[i].readingEnd++;
    }, "资源检查点与证书行不一致");
  }
});

test("a shared copy returns the reloaded offset, length and updated bytes",
    {timeout: watchdog(45000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport: {width: 390, height: 844}});
  const api = origin + "/api/artifact", code = page.locator("#formal-code");
  const push = pc => "61" + pc.toString(16).padStart(4, "0");
  let src = "335f52";
  // Two dynamic windows and one folded end pointer share the same
  // addition in the declaration, even though the calls have different inputs.
  for (let i = 0; i < 3; i++) {
    src += i === 1 ? "60336083" : "345f35";
    src += "81816004358050";
    const start = src.length / 2;
    const tail = "5780518252602090019060200190916020900391" + push(start) + "56";
    src += "5b60208310" + push(start + 8 + tail.length / 2) + tail;
    src += "5b805182528151600301815280518218835250505090016040518082038082a090a050";
  }
  const response = page.waitForResponse(api);
  await page.goto(origin + "/decompiler?source=0x" + src + "00");
  const {artifact} = await (await response).json();
  const f = artifact.formal, [copy] = f.certificate.functions;
  const call = copy.calls[1], term = "((x3 + x2) - x17)";
  assert.equal(copy.calls.length, 3);
  assert.equal(f.reading.slice(call.readingStart, call.readingEnd), "f0(buffer, x15, 131, 51)");
  assert.ok(f.text.includes("let x18 = @gas(3, 3, 3) " + term + ";"));
  await code.waitFor();
  for (const full of [false, true]) {
    if (full) await page.locator("#toggle-gas").click();
    assert.equal(await code.textContent(), full ? f.text : f.reading);
    await inspectToken(page, code, "f0", full ? call.start : call.readingStart);
    assert.match(await page.locator("#term-rule").textContent(), /偏移 64 重新读取起点.*51 \+ 131 − 起点.*256 位回绕/);
    assert.match(await page.locator("#term-example").textContent(), /x2: uint256 ← 131 · 目标偏移\nx3: uint256 ← 51 · 字节数/);
    await page.keyboard.press("Escape");
    await page.evaluate(() => getSelection().removeAllRanges());
  }
  const reject = async (alter, conflict = "复制结果、游标或费用与证书不一致") => {
    const bad = structuredClone(artifact);
    alter(bad);
    await page.route(api, route => route.fulfill({json: {analysisMs: 1, artifact: bad}}), {times: 1});
    await page.reload();
    await page.locator("#artifact-progress").filter({hasText: conflict}).waitFor();
    assert.ok(await page.locator("#artifact-result").isHidden());
  };
  // Change both texts together. Projection agreement alone does not
  // establish the arithmetic or the three binding positions.
  for (const [before, after] of [[term, "((x3 + x1) - x17)"], ["(x17, x18, x16)", "(x18, x17, x16)"]]) {
    await reject(({formal}) => {
      for (const view of ["text", "reading"]) {
        assert.ok(formal[view].includes(before));
        formal[view] = formal[view].replace(before, after);
      }
    });
  }
  await reject(({formal}) => {
    formal.text = formal.text.replace("@gas(3, 3, 3) " + term, "@gas(3, 3, 4) " + term);
  });
  await reject(({formal}) => {
    formal.text = formal.text.replace("memory(3, 64, 32, 0)", "memory(3, 65, 32, 0)");
  });
  await reject(({mapping}) => {
    const pos = mapping.filter(m => m.role === "value" && f.text.slice(m.start, m.end) === term)[1];
    pos.end--;
    pos.readingEnd--;
  });
  await reject(({formal}) => formal.certificate.functions[0].calls[1].readingStart++, "函数声明、调用位置与正文不一致");
});

test("an event value links to the original memory range and its charge",
    {timeout:watchdog(30000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath:process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport:{width:390, height:820}});
  const api = origin + "/api/artifact";
  const code = page.locator("#formal-code"), button = page.locator("#occurrence-links .log-link");
  const errors = [];
  page.on("pageerror", e => errors.push(e.message));
  for (const width of [1, 32]) {
    const input = "346061" + (width === 1 ? "53" : "52") + "6002600160" +
      width.toString(16).padStart(2, "0") + "6061a200";
    const response = page.waitForResponse(api);
    await page.goto(origin + "/decompiler?source=0x" + input);
    const {artifact} = await (await response).json();
    const f = artifact.formal, rows = f.certificate.rows;
    const statement = artifact.mapping.find(m => m.role === "statement" && rows[m.step].opcode === 0xa2);
    const writer = artifact.mapping.find(m => m.role === "value" && m.origins[0]?.kind === "word-writer");
    const fee = artifact.mapping.find(m => m.step === writer.step && m.role === "resource");
    const where = id => code.locator('[data-occurrence="' + id + '"]');
    await code.waitFor();
    assert.equal(await code.textContent(), f.reading);
    assert.equal(await where(writer.id).textContent(), "pack_bytes<uint" + 8*width + ">(evm.callvalue())");
    assert.equal(writer.precision, "conservative");
    assert.equal(rows[writer.step].opcode, width === 1 ? 0x53 : 0x52);
    assert.equal(rows[fee.step].pc, 3);
    assert.equal(rows[statement.step].pc, 12);
    await where(statement.id).press("Enter");
    const range = "[97, " + (97 + width) + ")";
    assert.equal(await button.textContent(), "LOG2 · 原内存 " + range + " · 查看 PC 3 的写入费用");
    await button.click();
    assert.equal(await page.locator("#toggle-gas").getAttribute("aria-pressed"), "true");
    assert.equal(await code.locator(".linked").textContent(), "memory(3, 97, " + width + ", 0)");
    assert.equal(await button.textContent(), "LOG2 · 原内存 " + range + " · 查看 PC 12 的日志");
    await button.click();
    assert.equal(await code.locator(".linked").getAttribute("data-occurrence"), statement.id);
    await page.locator("#close-source").click();
    await page.locator("#toggle-gas").click();
    assert.equal(await code.textContent(), f.reading);
  }
  assert.deepEqual(errors, []);
});

test("a shared pair of memory reads keeps both addresses and both charges",
    {timeout: watchdog(30000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport:{width:390, height:830}});
  const errors = [];
  page.on("pageerror", err => errors.push(err.message));
  const prefix = (await readFile(core + "Tests/Fixtures/shared-scalars.hex", "utf8")).trim();
  assert.ok(prefix.endsWith("00"));
  let input = prefix.slice(0, -2).replace(/^0x/, "") + "365f5f37";
  const load = i => "61" + (96 + 32*i).toString(16).padStart(4, "0") + "51";
  for (let i = 0; i < 48; i += 2) input += load(i) + load(i + 1) + "80558055";
  for (let i = 48; i < 64; i++) input += load(i) + "8055";
  const api = origin + "/api/artifact", response = page.waitForResponse(api);
  await page.goto(origin + "/decompiler?source=0x" + input + "00");
  const {artifact} = await (await response).json();
  const f = artifact.formal, code = page.locator("#formal-code");
  await code.waitFor();
  const read = Buffer.from(f.reading), text = Buffer.from(f.text);
  const def = f.certificate.functions.find(v => v.calls.length === 24);
  const name = "f" + def.id;
  assert.ok(text.subarray(def.body.start, def.body.end).toString().includes(
    "@gas(3, memory(3, x2, 32, 0)) unpack_bytes<uint256>(slice_zero_padded(x0, x2, 32))"));
  for (const [i, c] of def.calls.entries()) {
    const a = 96 + 64*i, args = "buffer, " + a + ", " + (a + 32) + ")";
    assert.equal(read.subarray(c.readingStart, c.readingEnd).toString(), name + "(" + args);
    assert.equal(text.subarray(c.start, c.end).toString(), name + "(@gas(3, memory(3, " + a + ", 32, 0)) " + args);
  }
  for (const full of [false, true]) {
    if (full) await page.locator("#toggle-gas").click();
    assert.equal(await code.textContent(), full ? f.text : f.reading);
    for (const i of [0, 1, 23]) {
      const a = 96 + 64*i, c = def.calls[i];
      const at = full ? text.subarray(0,c.start) : read.subarray(0,c.readingStart);
      await inspectToken(page, code, name, at.toString().length);
      assert.equal(await page.locator("#term-example").textContent(),
        "x0: bytes ← buffer · 缓冲区\nx1: uint256 ← " + a + " · 第一次读取\nx2: uint256 ← " +
        (a + 32) + " · 第二次读取");
      const rule = await page.locator("#term-rule").textContent();
      assert.ok(rule.includes(a + " 到 " + (a + 31)) && rule.includes((a + 32) + " 到 " + (a + 63)));
      assert.ok(rule.includes("右侧补零") && rule.includes("分别计费"));
      await page.keyboard.press("Escape");
      await page.evaluate(() => getSelection().removeAllRanges());
    }
  }
  // Keep the byte positions valid when changing the helper or its second address.
  for (const [from,to] of [["slice_zero_padded(x0, x2, 32)", "slice_zero_padded(x0, x1, 32)"],
                          ["buffer, 96, 128)", "buffer, 96, 012)"]]) {
    const changed = structuredClone(artifact);
    for (const k of ["text","reading"]) {
      changed.formal[k] = f[k].replace(from,to);
      assert.notEqual(changed.formal[k], f[k]);
    }
    await page.route(api, route => route.fulfill({json:{analysisMs:1,artifact:changed}}), {times:1});
    await page.reload();
    await page.locator("#artifact-progress").filter({hasText:"函数声明、调用位置与正文不一致"}).waitFor();
    assert.ok(await page.locator("#artifact-result").isHidden());
  }
  assert.deepEqual(errors, []);
});

test("shared prefixed words keep their literal arguments and all call sites",
    {timeout: watchdog(30000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport: {width: 390, height: 820}});
  const errors = [];
  page.on("pageerror", err => errors.push(err.message));
  const api = origin + "/api/artifact";
  const input = (await readFile(core + "Tests/Fixtures/shared-words.hex", "utf8")).trim();
  const response = page.waitForResponse(api);
  await page.goto(origin + "/decompiler?source=0x" + input);
  const {artifact} = await (await response).json();
  const code = page.locator("#formal-code"), menu = page.locator("#section-select");
  await code.waitFor();
  assert.equal(await code.textContent(), artifact.formal.reading);
  for (const prefix of ["12345678", "4e487b71"]) {
    const option = menu.locator("option").filter({hasText: "前缀 0x" + prefix});
    const name = await option.getAttribute("value");
    await menu.selectOption(name);
    assert.ok((await code.textContent()).includes('hex"' + prefix + '" ++ pack_bytes<uint256>(x0)'));
    const back = page.locator("#section-jump");
    assert.equal(await back.locator("option").count(), 8);
    await back.selectOption("0");
    const selected = () => page.evaluate(() => CSS.highlights.get("section-target").values().next().value.toString());
    assert.equal(await selected(), name + "(" + (prefix === "12345678" ? "0x" + "fd".repeat(32) : "0x10000") + ")");
  }
  const def = artifact.formal.certificate.functions.find(f =>
    artifact.formal.reading.slice(f.body.readingStart, f.body.readingEnd).startsWith('(hex"'));
  def.calls[0].readingEnd--;
  await page.route(api, req => req.fulfill({json: {analysisMs: 1, artifact}}), {times: 1});
  await page.reload();
  await page.locator("#artifact-progress").filter({hasText:"函数声明、调用位置与正文不一致"}).waitFor();
  assert.ok(await page.locator("#artifact-result").isHidden());
  assert.deepEqual(errors, []);
});

test("a shared transfer opens its checked destination and links back to the incoming tuple",
    {timeout: watchdog(30000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport: {width: 1160, height: 800}});
  const errors = [];
  page.on("pageerror", err => errors.push(err.message));
  const input = (await readFile(core + "Tests/Fixtures/shared-transfers.hex", "utf8")).trim();
  const response = page.waitForResponse(origin + "/api/artifact");
  await page.goto(origin + "/decompiler?source=0x" + input);
  const {artifact} = await (await response).json();
  const regions = artifact.formal.certificate.regions;
  const code = page.locator("#formal-code"), select = page.locator("#section-select");
  const jump = page.locator("#section-jump");
  await code.waitFor();
  assert.ok(regions.length > 1);
  assert.equal(await select.locator('option[value^="route-"]').count(), regions.length);
  assert.match(await select.locator('option[value="route-0"]').textContent(), /沿用 x1\.\.x2/);
  const direct = regions.find(r => r.jumps.some(p =>
    artifact.formal.reading.slice(p.readingStart, p.readingEnd) === String(r.tag)));
  assert.ok(direct);
  await select.selectOption("arm-0");
  const initial = await code.textContent();
  const point = await page.evaluate(() => {
    const span = CSS.highlights.get("section-route").values().next().value;
    const rect = span.getBoundingClientRect();
    return {x: rect.x + rect.width / 2, y: rect.y + rect.height / 2, tag: Number(span.toString())};
  });
  const dest = regions.find(r => r.tag === point.tag);
  assert.ok(dest && dest.jumps.length >= 2);
  await page.mouse.click(point.x, point.y);
  assert.equal(await select.inputValue(), "route-" + dest.tag);
  const plain = s => s.replace(/^ +/gm, "");
  for (const mode of ["reading", "text"]) {
    if (mode === "text") await page.locator("#toggle-gas").click();
    const {start,end,readingStart,readingEnd} = dest.body;
    const part = Buffer.from(artifact.formal[mode]).subarray(...(mode === "text" ?
      [start,end] : [readingStart,readingEnd]));
    assert.equal(plain(await code.textContent()), plain(part.toString()));
  }
  await page.locator("#toggle-gas").click();
  await page.locator("#section-back").click();
  assert.equal(await code.textContent(), initial);
  const follow = jump.locator('optgroup[label="继续到共享分支"] option').first();
  await jump.selectOption(await follow.getAttribute("value"));
  assert.equal(await select.inputValue(), "route-" + dest.tag);
  const back = jump.locator('optgroup[label="回到传入位置"] option');
  assert.equal(await back.count(), dest.jumps.length);
  await jump.selectOption(await back.first().getAttribute("value"));
  const selected = await page.evaluate(() => CSS.highlights.get("section-target").values().next().value.toString());
  assert.ok(selected.startsWith("(" + dest.tag + ", ") || selected === String(dest.tag));
  await select.selectOption("route-" + direct.tag);
  await jump.selectOption(await jump.locator('optgroup[label="回到传入位置"] option').first().getAttribute("value"));
  const literal = await page.evaluate(() => CSS.highlights.get("section-target").values().next().value.toString());
  assert.equal(literal, String(direct.tag));
  await page.locator("#section-all").click();
  assert.equal(await code.textContent(), artifact.formal.reading);
  // The dispatch label is declared outside the section. Its assignment
  // follows several lines whose common indentation has been stripped.
  await select.selectOption("route-0");
  for (const mode of ["reading", "text"]) {
    if (mode === "text") await page.locator("#toggle-gas").click();
    const snippet = await code.textContent();
    assert.ok(snippet.indexOf("x0 = ") > snippet.indexOf("\n"));
    await code.evaluate(el => {
      el.focus();
      const w = document.createTreeWalker(el, NodeFilter.SHOW_TEXT);
      while (w.nextNode()) {
        const m = /\bx0\b/.exec(w.currentNode.data);
        if (!m) continue;
        getSelection().setBaseAndExtent(w.currentNode, m.index, w.currentNode, m.index + 2);
        return;
      }
      throw new Error("missing label assignment");
    });
    await page.keyboard.press("F2");
    await page.getByRole("button", {name:"查看全文声明"}).click({timeout: watchdog(2500)});
    assert.equal(await select.inputValue(), "all");
    assert.equal(await code.textContent(), artifact.formal[mode]);
    const activeTerm = () => page.evaluate(() => CSS.highlights.get("lang-term").values().next().value.toString());
    assert.equal(await activeTerm(), "x0..x3");
    await page.getByRole("button", {name:"回到引用"}).click({timeout: watchdog(2500)});
    assert.equal(await select.inputValue(), "route-0");
    assert.equal(await code.textContent(), snippet);
    assert.equal(await activeTerm(), "x0");
    await page.keyboard.press("Escape");
  }
  regions.find(r => r.tag === 0).preserved = 3;
  await page.route(origin + "/api/artifact", req => req.fulfill({json: {analysisMs: 1, artifact}}), {times: 1});
  await page.reload();
  await page.locator("#artifact-progress").filter({hasText:"共享分支的标签"}).waitFor();
  assert.ok(await page.locator("#artifact-result").isHidden());
  assert.deepEqual(errors, []);
});

test("a shared return can put the store and its last memory price at one step",
    {timeout: watchdog(30000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser);
  const code = page.locator("#formal-code");
  const api = origin + "/api/artifact";
  for (const [opcode, size] of [["52", 32], ["53", 1]]) {
    // Dispatch through a saved PC. Filler labels put the image above
    // the small switch limit. Each helper passes on a word and bytes.
    let src = "600b6040525b5b604051565b366018575b345f5260205ff35b";
    for (let i = 0; i < 12; i++) {
      const offset = "60" + (128 + i).toString(16);
      src += "5f35806020526003018060405260040180606052" + offset + opcode + offset + "5150";
    }
    const response = page.waitForResponse(api);
    await page.goto(origin + "/decompiler?source=0x" + src + "60ff5ff3" + "5b00".repeat(28));
    const {artifact} = await (await response).json();
    const {text, reading, certificate} = artifact.formal;
    const writes = artifact.mapping.filter(m => m.role === "statement" &&
      reading.startsWith("buffer = overlay(x", m.readingStart));
    assert.equal(writes.length, 12);
    const price = w => artifact.mapping.find(m => m.id === w.step + ".resource");
    for (const [i, w] of writes.entries()) {
      const p = price(w);
      assert.equal(certificate.rows[w.step].opcode, Number.parseInt(opcode, 16));
      assert.equal(p.origins[0].pc, w.origins[0].pc);
      assert.deepEqual([p.readingStart, p.readingEnd], [w.readingStart, w.readingEnd]);
      assert.equal(text.slice(p.start, p.end), "memory(3, " + (128 + i) + ", " + size + ", 0)");
    }
    await code.waitFor();
    await page.locator("#section-select").selectOption("route-3");
    const w = writes[0], p = price(w);
    const occurrence = id => code.locator('[data-occurrence="' + id + '"]');
    assert.equal(await occurrence(w.id).textContent(), reading.slice(w.readingStart, w.readingEnd));
    await page.locator("#toggle-gas").click();
    assert.equal(await occurrence(p.id).textContent(), text.slice(p.start, p.end));
    await occurrence(p.id).click();
    assert.equal(await page.locator("tr.linked").getAttribute("data-pc"), String(w.origins[0].pc));

    const reject = async (mutate, message) => {
      const bad = structuredClone(artifact);
      mutate(bad.mapping.find(m => m.id === p.id));
      await page.route(api, route => route.fulfill({json:{analysisMs:1, artifact:bad}}), {times:1});
      await page.reload();
      await page.locator("#artifact-progress").filter({hasText:message}).waitFor();
      assert.ok(await page.locator("#artifact-result").isHidden());
    };
    await reject(m => { m.precision = "conservative"; }, "缓冲区写入、费用与来源位置不一致");
    await reject(m => { m.readingEnd--; }, "资源检查点与证书行不一致");
  }
});

test("sparse memory return tags retain their original destinations and entry statements",
    {timeout: watchdog(30000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport: {width: 1160, height: 800}});
  const errors = [];
  page.on("pageerror", err => errors.push(err.message));
  // Store the return PC at 64. The two linear JUMPDESTs are inlined.
  // The unused destinations put the image above the small switch limit.
  const input = "0x600b6040525b5b604051565b366018575b345f5260205ff35b335f5260205ff3" + "5b00".repeat(28);
  const api = origin + "/api/artifact";
  const response = page.waitForResponse(api);
  await page.goto(origin + "/decompiler?source=" + input);
  const {artifact} = await (await response).json();
  const regions = artifact.formal.certificate.regions;
  assert.deepEqual(regions.map(r => [r.tag, r.pc]), [[0, 5], [3, 24], [4, 16]]);
  const code = page.locator("#formal-code"), select = page.locator("#section-select");
  const jump = page.locator("#section-jump");
  await code.waitFor();
  assert.deepEqual(await select.locator('option[value^="route-"]').evaluateAll(es => es.map(e => e.value)),
    ["route-0", "route-3", "route-4"]);
  await select.selectOption("intro");
  const before = artifact.formal.reading.split("\nloop {")[0];
  assert.equal(await code.textContent(), before);
  await page.locator("#toggle-gas").click();
  assert.equal(await code.textContent(),
    artifact.formal.text.split("\nloop -> never {")[0].split("\n").slice(2).join("\n"));
  await page.getByRole("button", {name:"查看分支 0 →"}).click();
  assert.equal(await select.inputValue(), "route-0");
  await page.locator("#toggle-gas").click();
  await page.locator("#section-back").click();
  assert.equal(await code.textContent(), before);
  await page.getByRole("button", {name:"查看分支 0 →"}).click();
  const incoming = jump.locator('optgroup[label="回到传入位置"] option');
  await jump.selectOption(await incoming.getAttribute("value"));
  assert.equal(await select.inputValue(), "intro");
  assert.equal(await code.textContent(), before);
  await page.getByRole("button", {name:"查看分支 0 →"}).click();
  for (const [tag, name] of [[3, "evm.caller()"], [4, "evm.callvalue()"]]) {
    const edge = jump.locator('optgroup[label="继续到共享分支"] option').filter({hasText: "分支 " + tag});
    await jump.selectOption(await edge.getAttribute("value"));
    assert.equal(await select.inputValue(), "route-" + tag);
    assert.ok((await code.textContent()).includes(name));
    const prev = jump.locator('optgroup[label="回到传入位置"] option');
    await jump.selectOption(await prev.getAttribute("value"));
    assert.equal(await select.inputValue(), "route-0");
    const selected = await page.evaluate(() => CSS.highlights.get("section-target").values().next().value.toString());
    assert.equal(selected, String(tag));
  }
  // A plausible label, a duplicate, and a paired but shifted body are
  // independent mismatches. None may create a navigation target.
  for (const mutate of [
    r => { r.tag = 2; },
    r => { r.tag = 0; },
    r => { r.body.end--; r.body.readingEnd--; }
  ]) {
    const changed = structuredClone(artifact);
    mutate(changed.formal.certificate.regions[1]);
    await page.route(api, req => req.fulfill({json:{analysisMs: 1, artifact:changed}}), {times:1});
    await page.reload();
    await page.locator("#artifact-progress").filter({hasText:"共享分支的标签"}).waitFor();
    assert.ok(await page.locator("#artifact-result").isHidden());
  }
  // The HIR and disassembly share an index only for the same opcode.
  // Even another real JUMPDEST at an instruction boundary is unrelated.
  const originAt = artifact.mapping.find(m => m.id === regions[1].step + ".statement").origins[0];
  assert.equal(originAt.hirIndex, regions[1].pc);
  originAt.hirIndex = regions[2].pc;
  await page.route(api, req => req.fulfill({json:{analysisMs: 1, artifact}}), {times:1});
  await page.reload();
  await page.locator("#artifact-progress").filter({hasText:"来源引用或字节范围无效"}).waitFor();
  assert.ok(await page.locator("#artifact-result").isHidden());
  assert.deepEqual(errors, []);
});

test("large dispatchers open the first transfer without skipping entry checks",
    {timeout: watchdog(40000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport: {width: 390, height: 820}});
  const errors = [];
  page.on("pageerror", err => errors.push(err.message));
  const code = page.locator("#formal-code"), select = page.locator("#section-select");
  // The first program transfers before the store. The second performs
  // a store in the prologue. Both reach the same two return shapes.
  const tail = "345f55".repeat(1000) + "335f5260205ff3" + "5b00".repeat(28);
  for (const [prefix, first] of [
    ["6003565b600e6040525b604051565b36601b575b345f5260205ff35b", "route-0"],
    ["600b6040525b5b604051565b366018575b345f5260205ff35b", "intro"]
  ]) {
    await page.goto(origin + "/decompiler?source=0x" + prefix + tail);
    await code.waitFor();
    assert.equal(await select.inputValue(), first);
    if (first === "route-0") {
      assert.match(await code.textContent(), /evm\.calldatasize/);
      await page.getByRole("button", {name:"← 查看初始化"}).click();
      assert.equal(await code.textContent(), 'mut buffer = hex"";\nmut x0 = 0;');
    } else {
      assert.match(await code.textContent(), /overlay\(buffer, 64,/);
    }
    await page.getByRole("button", {name:"查看分支 0 →"}).click();
    assert.equal(await select.inputValue(), "route-0");
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
    await page.locator("#section-all").click();
    assert.ok((await code.textContent()).split("\n").length >= 1000);
  }
  assert.deepEqual(errors, []);
});

test("loop inputs retain a stable comparison and navigate the first iteration in both views",
    {timeout: watchdog(30000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport:{width:360,height:820}});
  const errors = [];
  page.on("pageerror", e => errors.push(e.message));
  const source = "0x5f3560e01c6312345678146011575f80fd5b600435805f52600260205260405f205450803410" +
    "61002d575f80fd5b5b600a90048061002e575f5260205ff3";
  const api = origin + "/api/artifact", row = page.locator("#abi-rows tr").first();
  const selected = () => page.evaluate(() => CSS.highlights.get("abi-target").values().next().value.toString());
  async function load() {
    const reply = page.waitForResponse(api);
    await page.goto(origin + "/decompiler?source=" + source);
    const {artifact} = await (await reply).json();
    await page.locator("#formal-code").waitFor();
    await page.locator("#toggle-abi").click();
    return artifact;
  }
  const artifact = await load();
  const [p] = artifact.layouts[0].params;
  const [,stable,first] = p.uses;
  assert.equal(stable.role, first.role);
  assert.equal(await row.locator("code").first().textContent(), "uint256");
  for (const [button, target, expected] of [
    [/^无符号运算/, stable, "(evm.callvalue() >= x2)"],
    [/循环初值/, first.loopInput, "x2"],
    [/首轮无符号运算/, first, "(x7 / 10)"]
  ]) {
    await row.getByRole("button", {name:button}).click();
    assert.equal(await selected(), expected);
    await page.locator("#toggle-gas").click();
    assert.equal(await selected(), Buffer.from(artifact.formal.text).subarray(target.start, target.end).toString());
    await page.locator("#toggle-gas").click();
    assert.equal(await selected(), expected);
  }
  // The same argument occurs in the earlier order comparison. That
  // occurrence is outside the initializer, even with both spans intact.
  const input = first.loopInput;
  const f = artifact.formal.text.indexOf("x2", stable.start);
  const r = artifact.formal.reading.indexOf("x2", stable.readingStart);
  assert.ok(f < stable.end && r < stable.readingEnd && f >= stable.start && r >= stable.readingStart);
  for (const stale of [{...input, readingStart:input.readingEnd},
      {start:f, end:f+2, readingStart:r, readingEnd:r+2}]) {
    first.loopInput = stale;
    await page.route(api, route => route.fulfill({json:{analysisMs:1, artifact}}), {times:1});
    await load();
    assert.equal(await row.locator("code").first().textContent(), "unknown");
    assert.equal(await row.getByRole("button", {name:/首轮|循环初值/}).count(), 0);
    assert.equal(await row.getByRole("button", {name:/^无符号运算/}).count(), 1);
  }
  assert.deepEqual(errors, []);
});

test("zero tests share the exact operand destination and keep foreign checks out",
    {timeout: watchdog(30000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport:{width:360, height:780}});
  const errors = [];
  page.on("pageerror", err => errors.push(err.message));
  const prefix = "0x5f3560e01c6312345678146011575f80fd5b600435";
  const api = origin + "/api/artifact";
  const rows = page.locator("#abi-rows tr"), code = page.locator("#formal-code");
  const selected = () => code.evaluate(() => CSS.highlights.get("abi-target").values().next().value.toString());
  async function load(source) {
    const reply = page.waitForResponse(api);
    await page.goto(origin + "/decompiler?source=" + source);
    const {artifact} = await (await reply).json();
    await code.waitFor();
    await page.locator("#toggle-abi").click();
    return artifact;
  }
  // A single surviving unsigned comparison also isolates zero. It
  // should offer one destination in both views. Moving the endpoint
  // from 1 to 2 must invalidate a stale zero role on the same operator.
  const check = await load(prefix + "8060019010156021575f80fd5b5f5500");
  const checks = check.layouts[0].params[0].uses;
  const boundary = checks.find(u => u.role === "zero");
  const order = checks.find(u => u.role === "unsigned");
  assert.equal(boundary.operation, "<");
  assert.deepEqual({...boundary, role:"unsigned"}, order);
  const testLink = rows.first().getByRole("button", {name:/无符号零值判断/});
  assert.equal(await rows.first().locator(".abi-uses button").count(), 2);
  await testLink.click();
  assert.equal(await selected(), "(x2 < 1)");
  await page.locator("#toggle-gas").click();
  assert.equal(await selected(), Buffer.from(check.formal.text).subarray(boundary.start, boundary.end).toString());
  const two = await load(prefix + "8060029010156021575f80fd5b5f5500");
  const otherUses = two.layouts[0].params[0].uses;
  two.layouts[0].params[0].candidate = "uint256"; // Missing byUse marker.
  assert.ok(!otherUses.some(u => u.role === "zero"));
  otherUses.push({...otherUses.find(u => u.role === "unsigned"), role:"zero"});
  await page.route(api, route => route.fulfill({json:{analysisMs:1, artifact:two}}), {times:1});
  await load(two.source);
  assert.match(await rows.first().textContent(), /unknown/);
  assert.equal(await testLink.count(), 0);
  await rows.first().getByRole("button", {name:/无符号运算/}).click();
  assert.equal(await selected(), "(x2 < 2)");
  // Even intact projections of a real check can refer to a different
  // argument. Reject its use as zero evidence for the first head.
  const foreign = await load(prefix + "5f5560243560019010156025575f80fd5b00");
  const [firstWord, secondWord] = foreign.layouts[0].params;
  const later = secondWord.uses.find(u => u.role === "unsigned");
  firstWord.uses.push({...later, role:"zero"});
  await page.route(api, route => route.fulfill({json:{analysisMs:1, artifact:foreign}}), {times:1});
  await load(foreign.source);
  assert.equal(await testLink.count(), 0);
  await rows.nth(1).getByRole("button", {name:/无符号运算/}).click();
  assert.equal(await selected(), "(abi.head(1) < 1)");

  assert.ok(await page.locator("#abi-layouts").evaluate(el => el.scrollWidth <= el.clientWidth));
  assert.deepEqual(errors, []);
});

test("dynamic element fields and conditional head reads navigate their own spans",
    {timeout: watchdog(30000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport: {width: 1140, height: 830}});
  const errors = [];
  page.on("pageerror", err => errors.push(err.message));
  const prefix = "0x5f3560e01c6312345678146011575f80fd5b600435";
  const api = origin + "/api/artifact";
  const rows = page.locator("#abi-rows tr"), code = page.locator("#formal-code");
  const selected = () => code.evaluate(() => CSS.highlights.get("abi-target").values().next().value.toString());
  const unlimited = api + "?context=unrestricted";
  async function load(source, unrestricted = false) {
    const reply = page.waitForResponse(unrestricted ? unlimited : api);
    await page.goto(origin + "/decompiler?source=" + source + (unrestricted ? "&context=unrestricted" : ""));
    const {artifact} = await (await reply).json();
    await code.waitFor();
    await page.locator("#toggle-abi").click();
    return artifact;
  }
  const indexed = prefix + "80806004013560a0020160240136901160695760240160243560a00201803573" +
    "ff".repeat(20) + "165f52604001356f" + "ff".repeat(16) + "1660205260405ff35b5f5ffd";
  const artifact = await load(indexed);
  const [p] = artifact.layouts[0].params;
  assert.deepEqual(p.elementFields.map(f => [f.offset, f.candidate]), [[0, "address"], [64, "uint128"]]);
  assert.equal(await rows.count(), 4);
  assert.match(await rows.nth(1).textContent(), /元素 i.*address.*字段 \+0 · x3 \+ 32 \+ i × 160/);
  assert.match(await rows.nth(2).textContent(), /元素 i.*uint128.*字段 \+64 · x3 \+ 32 \+ i × 160 \+ 64/);
  for (const view of ["reading", "text"]) {
    if (view === "text") await page.locator("#toggle-gas").click();
    for (const [i, expected] of ["evm.calldataload(x12)", "abi.field(x12, 2)"].entries()) {
      await rows.nth(i+1).getByRole("button").click();
      assert.equal(await selected(), expected);
      assert.equal(await code.textContent(), artifact.formal[view]);
    }
  }
  await page.setViewportSize({width: 360, height: 720});
  assert.ok(await page.locator("#abi-layouts").evaluate(el => el.scrollWidth <= el.clientWidth));
  await page.setViewportSize({width: 1100, height: 810});

  // A stale dynamic field is outside the element or points at another
  // read. Reject this optional annotation without damaging the code.
  const last = p.elementFields[1];
  const stale = f => ({...artifact.layouts[0], params: [{...p, elementFields: [f]}]});
  artifact.layouts.push(stale({...last, offset: p.stride}), stale({...last, offset: 3}),
    stale({...last, readingStart: p.readingStart}), stale({...last, end: undefined}));
  await page.route(api, req => req.fulfill({
    contentType: "application/json", body: JSON.stringify({analysisMs: 1, artifact})
  }), {times: 1});
  await load(indexed);
  assert.equal(await page.locator("#abi-selector option").count(), 1);
  assert.equal(await code.textContent(), artifact.formal.reading);
  const conditional = await load(prefix + "60215760243560ff166023565b5f5b5f5260205ff3");
  assert.match(await rows.nth(1).textContent(), /arg1.*unknown.*分支内读取/);
  const branch = page.locator("#abi-branch");
  assert.match(await branch.textContent(), /分支正文 6 行.*共用逻辑/);
  await branch.getByRole("button", {name: /开头/}).click();
  assert.equal(await selected(), "let x3 = if (abi.head(0) != 0) {");
  await page.locator("#toggle-gas").click();
  assert.equal(await selected(), "@inline x2 = @gas(1, 3) abi.head(0);");
  await branch.getByRole("button", {name: /末尾/}).click();
  assert.equal(await selected(), conditional.formal.text.split("\n").at(-1));
  await page.locator("#toggle-gas").click();
  assert.equal(await selected(), "return pack_bytes<uint256>(x3)");
  await rows.nth(1).getByRole("button").click();
  assert.equal(await selected(), "abi.head(1)");
  await page.locator("#toggle-gas").click();
  assert.equal(await selected(), "abi.head(1)");
  assert.equal(await code.textContent(), conditional.formal.text);

  // A stale optional branch range must not suppress valid word links.
  conditional.layouts[0].branch.readingStart++;
  await page.route(api, req => req.fulfill({
    contentType: "application/json", body: JSON.stringify({analysisMs: 1, artifact: conditional})
  }), {times: 1});
  await load(conditional.source);
  assert.equal(await branch.textContent(), "");
  await rows.nth(1).getByRole("button").click();
  assert.equal(await selected(), "abi.head(1)");

  await load(prefix + "801515025f5260205ff3");
  assert.match(await rows.nth(0).textContent(), /unknown.*非零检测.*原值参与算术/);
  await load(prefix + "80151581146020575f5ffd5b6007025f5260205ff3");
  assert.match(await rows.nth(0).textContent(), /bool.*转为 0 或 1.*与规范编码比较/);

  const bounded = await load(prefix + "60058110601f575f5ffd5b6020025f5260205ff3");
  assert.match(await rows.first().textContent(), /unknown.*通过这处检查时< 5/);
  await rows.first().locator(".abi-bound button").click();
  assert.equal(await selected(), "(x2 >= 5)");
  await page.locator("#toggle-gas").click();
  assert.equal(await selected(), "(x2 >= 5)");
  bounded.layouts[0].params[0].upperBound.exclusive = "256";
  await page.route(api, route => route.fulfill({json: {analysisMs: 1, artifact: bounded}}), {times: 1});
  await load(bounded.source);
  assert.equal(await rows.first().locator(".abi-bound").count(), 0);
  assert.equal(await rows.first().locator(".abi-uses button").count(), 2);
  // The same exclusive limit can have a different operand order.
  // A word complement has to be evaluated at exactly 256 bits.
  for (const [guard, term, limit] of [
    ["600160601b81106022", "(x2 >= (1 << 96))", "2^96"],
    ["600160601b8181116023", "((1 << 96) <= abi.head(0))", "2^96"],
    ["608060f81b8111156023", "(x2 > (128 << 248))", "0x8" + "0".repeat(62) + "1"],
    ["638000000060601b8181116026", "((0x80000000 << 96) <= abi.head(0))", "2^127"],
    ["600560601b81106022", "(x2 >= (5 << 96))", "0x5" + "0".repeat(24)],
    ["6001198111156021", "(x2 > evm.not(1))", "0x" + "f".repeat(64)]
  ]) {
    const sample = await load(prefix + guard + "575f5ffd5b6020025f5260205ff3");
    const link = rows.first().locator(".abi-bound button");
    assert.equal(await link.textContent(), "< " + limit + " ↗");
    await link.click();
    assert.equal(await selected(), term);
    await page.locator("#toggle-gas").click();
    const bound = sample.layouts[0].params[0].upperBound;
    assert.equal(await selected(), Buffer.from(sample.formal.text).subarray(bound.start, bound.end).toString());
    bound.exclusive = String(BigInt(bound.exclusive) - 1n);
    await page.route(api, route => route.fulfill({json:{analysisMs:1, artifact:sample}}), {times:1});
    await load(sample.source);
    assert.equal(await link.count(), 0);
    assert.ok(await rows.first().getByRole("button").count());
  }
  // The displayed failure test compares TIMESTAMP on the left.
  // Its complement must not supply a type or hide the store link.
  const timed = await load(prefix + "42811015601f575f5ffd5b5f5500");
  const [clock, put] = timed.layouts[0].params[0].uses;
  assert.equal(clock.operation, ">");
  assert.equal(put.role, "stored");
  assert.match(await rows.first().textContent(), /uint256.*无符号运算.*存储写入值/);
  await rows.first().locator(".abi-uses button").first().click();
  assert.equal(await selected(), "(evm.timestamp() > x2)");
  await page.locator("#toggle-gas").click();
  assert.equal(await selected(), "(evm.timestamp() > @gas(3, 3, 3, 3, 10) x2)");
  clock.operation = "<=";
  await page.route(api, route => route.fulfill({json:{analysisMs:1, artifact:timed}}), {times:1});
  await load(timed.source);
  assert.match(await rows.first().textContent(), /unknown.*存储写入值/);
  assert.equal(await rows.first().locator(".abi-uses button").count(), 1);

  const amount = await load(prefix + "80602435106020575f5ffd5b6020025f5260205ff3");
  assert.match(await rows.first().textContent(), /uint256.*按原值的运算推断，位宽未校验/);
  const mislabeled = structuredClone(amount);
  const reportedUses = mislabeled.layouts[0].params[0].uses;
  assert.deepEqual(reportedUses.map(u => u.operation), [">=", "*"]);
  assert.equal(await rows.first().locator(".abi-uses button").last().getAttribute("title"), "定位 * 的参数用法");
  // Both names denote arithmetic, and both byte ranges remain valid.
  // Only a multiplication is present at these coordinates.
  reportedUses[1].operation = "-";
  await page.route(api, route => route.fulfill({json: {analysisMs: 1, artifact: mislabeled}}), {times: 1});
  await load(mislabeled.source);
  assert.match(await rows.first().textContent(), /unknown.*无符号运算/);
  assert.equal(await rows.first().locator(".abi-uses button").count(), 1);
  assert.equal(await code.textContent(), mislabeled.formal.reading);
  amount.layouts[0].params[0].uses.pop();
  await page.route(api, route => route.fulfill({json: {analysisMs: 1, artifact: amount}}), {times: 1});
  await load(amount.source);
  assert.match(await rows.first().textContent(), /unknown/);

  // A comparison of two variables can carry a zero hint from an
  // earlier loop iteration. Link the comparison without using the hint
  // to promote a quotient on its own to a numeric type.
  const operands = await load(prefix + "6024358181046021575f5ffd5b818114602b575f5ffd5b016020025f5260205ff3");
  const words = operands.layouts[0].params[0];
  assert.equal(words.candidate, "uint256");
  assert.deepEqual(words.uses.map(u => u.operation), ["/", "+"]);
  const eq = operands.mapping.find(loc => loc.role === "statement" &&
    operands.formal.reading.slice(loc.readingStart, loc.readingEnd) === "(x3 == x2)");
  assert.ok(eq);
  const {start, end, readingStart, readingEnd} = eq;
  words.uses.push({role:"zero", operation:"==", start, end, readingStart, readingEnd});
  for (const keepArithmetic of [true, false]) {
    if (!keepArithmetic) words.uses.splice(1, 1);
    await page.route(api, route => route.fulfill({json:{analysisMs:1, artifact:operands}}), {times:1});
    await load(operands.source);
    const label = await rows.first().textContent();
    assert.match(label, keepArithmetic ? /uint256.*算术/ : /unknown/);
    assert.doesNotMatch(label, /与零比较/);
    await rows.first().getByRole("button", {name:/变量间比较/}).click();
    assert.equal(await selected(), "(x3 == x2)");
  }

  const key = prefix + "805f52600360205260405f205490";
  const index = await load(key + "045f5260205ff3");
  assert.match(await rows.first().textContent(), /uint256.*映射键.*无符号运算/);
  await rows.first().locator(".abi-uses button").first().click();
  assert.match(await selected(), /slot\.mapping\(/);
  index.layouts[0].params[0].uses.find(u => u.role === "unsigned").operation = "<";
  await page.route(api, route => route.fulfill({json: {analysisMs: 1, artifact: index}}), {times: 1});
  await load(index.source);
  assert.match(await rows.first().textContent(), /unknown/);
  await load(prefix + "803411601e575f5ffd5b5f5f5f5f84602a5af15000");
  assert.match(await rows.first().textContent(), /uint256.*无符号运算.*调用金额/);
  await load(prefix + "801515908034029004015f5260205ff3");
  assert.match(await rows.first().textContent(), /uint256.*位宽未校验.*非零检测.*原值参与算术/);

  // The cursor reload now resolves to the previous allocation plus
  // 32 bytes. A shifted read must not inherit the matching index.
  const base = prefix.slice(0,-6) + "6040516020016040526040516004356004018035602002906020018260200137";
  const array = offset => base + "60" + offset + "015173" + "ff".repeat(20) + "165f5260205ff3";
  await load(array("20"));
  assert.match(await rows.first().textContent(), /address\[\].*uint160\[\]/);
  await load(array("21"));
  assert.match(await rows.first().textContent(), /unknown\[\]/);

  // This cursor is a statically known address. The original copy
  // supplies the index evidence, and both links target the final code.
  const pointer = offset => "0x60806040525f3560e01c6312345678146016575f80fd5b" +
    "604051600435600401803560200290602001826020013760" + offset +
    "015173" + "ff".repeat(20) + "165f5260205ff3";
  const fixed = await load(pointer("20"));
  assert.ok(fixed.formal.reading.includes("overlay(buffer, 160,"));
  assert.match(await rows.first().textContent(), /address\[\].*uint160\[\]/);
  await rows.first().getByRole("button").first().click();
  assert.equal(await selected(), "abi.head(0)");
  await page.locator("#toggle-gas").click();
  assert.equal(await selected(), "abi.head(0)");
  await load(pointer("21"));
  assert.match(await rows.first().textContent(), /unknown\[\]/);

  const signed = await load(prefix + "80601c575f5ffd5b5f135f5260205ff3");
  assert.match(await rows.first().textContent(), /int256.*按原值的运算推断.*与零比较.*有符号运算/);
  await rows.first().locator(".abi-uses button").last().click();
  assert.equal(await selected(), "evm.sgt(0, x2)");
  await page.locator("#toggle-gas").click();
  assert.equal(await selected(), "evm.sgt(0, x2)");
  const argument = signed.layouts[0].params[0];
  const sign = argument.uses.find(u => u.role === "signed");
  const zero = argument.uses.find(u => u.role === "zero");
  Object.assign(zero, {start:sign.start, end:sign.end, readingStart:sign.readingStart, readingEnd:sign.readingEnd});
  await page.route(api, route => route.fulfill({json:{analysisMs:1, artifact:signed}}), {times:1});
  await load(signed.source);
  assert.match(await rows.first().textContent(), /unknown/);
  await load(prefix + "80602435106020575f5ffd5b5f5500");
  assert.match(await rows.first().textContent(), /uint256.*无符号运算.*存储写入值/);
  await rows.first().locator(".abi-uses button").last().click();
  assert.equal(await selected(), "evm.sstore(0, x2)");
  await load(prefix + "80602435106020575f5ffd5b5f905500");
  assert.match(await rows.first().textContent(), /unknown.*存储槽/);
  await load(prefix + "80600702600860098309015f5260205ff3");
  assert.match(await rows.first().textContent(), /uint256.*算术.*模运算/);

  await load(prefix + "60020b5f5260205ff3");
  assert.match(await rows.nth(0).textContent(), /int24.*仅观察到用法.*24 位符号扩展/);
  await load(prefix + "807fffffffff" + "00".repeat(28) + "1681146040575f5ffd5b5f5260205ff3");
  assert.match(await rows.nth(0).textContent(), /bytes4.*32 位高位掩码.*与规范编码比较/);
  await load(prefix + "80806004013501602401369011602f57602401355f5260205ff35b5f5ffd");
  assert.match(await rows.nth(0).textContent(), /bytes.*也兼容 string.*读长度/);
  assert.match(await rows.nth(1).textContent(), /内容 \+0.*读取 32 字节/);
  await rows.nth(1).getByRole("button").click();
  assert.match(await selected(), /^evm\.calldataload\(/);

  // With no bounds before two copies, both lengths matter. Keep the
  // observed type independent and navigate both actual length words.
  const allocate = "60040180356040518160200260200181016040528181529160200190602002908260200137";
  const arrays = "0x60806040525f3560e01c6312345678146016575f5ffd5b600435" +
    allocate + "602435" + allocate + "506020015173" + "ff".repeat(20) + "165f5260205ff3";
  const metered = await load(arrays);
  assert.equal(metered.layouts[0].params[0].candidate, "address[]");
  assert.match(await rows.first().textContent(), /address\[\].*复制范围受入口 gas 限制/);
  assert.equal(await rows.locator(".abi-condition").count(), 0);
  const copied = await load(arrays, true);
  assert.equal(metered.formal.reading, copied.formal.reading);
  const [firstArray, otherArray] = copied.layouts[0].params;
  assert.deepEqual(firstArray.ifLengthsFit64, {candidate: "address[]", words: [0, 1]});
  assert.equal(firstArray.candidate, "unknown[]");
  const condition = rows.first().locator(".abi-condition");
  assert.match(await condition.textContent(), /arg0.*arg1.*长度均小于 2⁶⁴.*address\[\].*uint160\[\]/);
  assert.equal(await rows.first().locator("td").first().locator("code").textContent(), "unknown[]");
  await condition.getByRole("button", {name: /arg1/}).click();
  const length = otherArray.lengthRead;
  assert.equal(await selected(), copied.formal.reading.slice(length.readingStart, length.readingEnd));
  await page.locator("#toggle-gas").click();
  assert.equal(await selected(), copied.formal.text.slice(length.start, length.end));
  assert.equal(await code.textContent(), copied.formal.text);
  firstArray.ifLengthsFit64.words = [0];
  Object.assign(otherArray, {candidate:"address[]", bits:160});
  otherArray.evidence.push("mask", "index", "paidCopy");
  await page.route(unlimited, route => route.fulfill({
    contentType: "application/json", body: JSON.stringify({analysisMs: 1, artifact: copied})
  }), {times: 1});
  await load(copied.source, true);
  assert.doesNotMatch(await rows.nth(1).textContent(), /address|复制范围受入口 gas 限制/);
  assert.match(await rows.nth(1).textContent(), /unknown\[\]/);
  assert.equal(await rows.locator(".abi-condition").count(), 0);
  assert.equal(await rows.count(), 2);
  assert.match(await rows.first().textContent(), /unknown\[\].*复制/);

  // Two distinct selector comparisons can reach a single ABI load.
  await load("0x5f3560e01c80631122334414601b57635566778814601d575f5ffd5b505b6004355f5260205ff3");
  for (const selector of ["0x11223344", "0x55667788"]) {
    await page.locator("#abi-selector").selectOption(selector);
    await page.locator("#abi-jump").click();
    assert.ok((await selected()).includes(selector));
    assert.match(await branch.textContent(), /共用正文 1 行.*其他路径/);
    await branch.getByRole("button", {name: /开头/}).click();
    assert.equal(await selected(), "return pack_bytes<uint256>(abi.head(0))");
    await rows.nth(0).getByRole("button").click();
    assert.equal(await selected(), "abi.head(0)");
  }
  assert.deepEqual(errors, []);
});

// Use real, repeated CALLDATALOAD spans. Only the candidate annotations are
// mocked here, independently of how the pinned backend classifies this sample.
test("optional ABI candidates navigate both projections without changing the source map or downloads",
    {timeout: watchdog(30000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport: {width: 1240, height: 820}});
  const errors = [];
  page.on("pageerror", err => errors.push(err.message));
  const source = "0x5f3560e01c80631122334414601c5780635566778814602e575f5ffd" +
    "5b60043560243560443501015f5260205ff3".repeat(2);
  const api = origin + "/api/artifact";
  const {artifact} = await (await fetch(api, {method: "POST", body: source})).json();
  const {reading, text} = artifact.formal;
  const heads = artifact.disassembly.filter(site => site.bytes === "0x35").slice(1).map(site =>
    artifact.mapping.find(m => m.role !== "resource" && m.origins.some(o => o.pc === site.pc)));
  const param = (index, extra) => {
    const {start, end, readingStart, readingEnd} = heads[index];
    const word = index % 3;
    return {word, offset: 4 + 32 * word, local: 3 + index, bits: null, base: null, length: null,
      stride: null, fields: [], start, end, readingStart, readingEnd, ...extra};
  };
  const layout = (selector, params) => {
    const original = artifact.layouts.find(item => item.selector === selector);
    assert.ok(original);
    return {...original, params};
  };
  artifact.layouts = [
    layout("0x11223344", [
      param(0, {kind: "word", candidate: "address", bits: 160, evidence: ["head", "mask"]}),
      param(1, {kind: "array", candidate: "address[]", base: 9, length: 10, stride: 32,
        evidence: ["head", "base", "length", "bounds", "index"]}),
      param(2, {kind: "tuple", candidate: "tuple", base: 11, evidence: ["head", "fields"],
        fields: [{offset: 32, candidate: "bool", local: 12, bits: 1}]})
    ]),
    layout("0x55667788", [param(3, {kind: "bytes", candidate: "bytes", stride: 1,
      evidence: ["head", "copy"]})])
  ];
  artifact.layouts.push({...artifact.layouts[0], end: text.length + 1});
  // A stale projection with the same word read in a different branch.
  const stale = {...artifact.layouts[0].params[0],
    readingStart: heads[3].readingStart, readingEnd: heads[3].readingEnd};
  artifact.layouts.push({...artifact.layouts[0], params: [stale]});
  await page.route(api, route => route.fulfill({
    contentType: "application/json", body: JSON.stringify({analysisMs: 1, artifact})
  }), {times: 1});
  await page.goto(origin + "/decompiler?source=" + source);
  const code = page.locator("#formal-code"), panel = page.locator("#abi-layouts");
  const toggle = page.locator("#toggle-abi"), full = page.locator("#toggle-fullscreen");
  const highlighted = () => code.evaluate(() => {
    const target = CSS.highlights.get("abi-target").values().next().value;
    return [target.toString(), target.startContainer.parentElement.closest(".occurrence").dataset.occurrence];
  });
  await code.waitFor();
  assert.ok(await panel.isHidden());
  await code.locator(".role-value").first().click();
  const selected = await page.locator("#selection-info").textContent();
  const markup = await code.innerHTML();
  await toggle.click();
  assert.equal(await page.locator("#abi-selector option").count(), 2);
  assert.match(await panel.textContent(), /推断.*未经认证/s);
  assert.match(await panel.textContent(), /address.*160 位掩码.*address\[\].*步长 32 字节/s);
  assert.match(await panel.textContent(), /结构体.*bool.*x11 \+ 32/s);
  await page.locator("#abi-jump").click();
  assert.match((await highlighted())[0], /^\(0x11223344 == .+\)$/);
  await page.locator("#abi-selector").selectOption("0x55667788");
  assert.match((await highlighted())[0], /^\(0x55667788 != .+\)$/);
  await panel.getByRole("button", {name: /arg0/}).click();
  const h = heads[3];
  assert.deepEqual(await highlighted(), [reading.slice(h.readingStart, h.readingEnd), h.id]);
  assert.equal(await code.innerHTML(), markup);
  assert.equal(await page.locator("#selection-info").textContent(), selected);
  await full.click();
  await page.setViewportSize({width: 320, height: 568});
  assert.ok(await panel.isVisible());
  await page.locator("#toggle-gas").click();
  assert.deepEqual(await highlighted(), [text.slice(h.start, h.end), h.id]);
  assert.equal(await code.textContent(), text);
  await page.locator("#abi-selector").selectOption("0x11223344");
  assert.ok(await panel.evaluate(el => el.scrollWidth <= el.clientWidth));
  assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
  await toggle.click();
  assert.ok(await panel.isHidden());
  await page.keyboard.press("Escape");
  await page.locator("#toggle-gas").click();
  assert.equal(await code.textContent(), reading);
  for (const [id, expected] of [["#download-text", text], ["#download-json", JSON.stringify(artifact)]]) {
    const download = page.waitForEvent("download");
    await page.locator(id).click();
    assert.equal(await readFile(await (await download).path(), "utf8"), expected);
  }
  await page.locator('[data-runtime="0x61ab"]').click();
  await page.waitForFunction(() => document.querySelector("#formal-code").textContent === "stop");
  assert.ok(await toggle.isHidden());
  assert.ok(await page.evaluate(() => !CSS.highlights.has("abi-target")));
  assert.deepEqual(errors, []);
});

test("signature hints are lazy, optional and separate from observed ABI heads",
    {timeout: watchdog(30000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const api = origin + "/api/artifact";
  const source = "0x5f3560e01c63a9059cbb146011575f5ffd5b600435602435015f5260205ff3";
  const {artifact} = await (await fetch(api, {method: "POST", body: source})).json();
  const {reading} = artifact.formal;
  const head = (pc, word, candidate) => {
    const loc = artifact.mapping.find(m => m.role !== "resource" && m.origins.some(o => o.pc === pc));
    return {start: loc.start, end: loc.end, readingStart: loc.readingStart, readingEnd: loc.readingEnd,
      word, offset: 4 + word * 32, fields: [], evidence: ["head"], kind: "word", candidate};
  };
  const params = [head(20, 0, "address"), head(23, 1, "unknown")];
  const layout = {...artifact.layouts.find(item => item.selector === "0xa9059cbb"), params};
  assert.equal(layout.selector, "0xa9059cbb");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport: {width: 390, height: 844}});
  const errors = [], requests = [];
  page.on("pageerror", e => errors.push(e.message));
  const toggle = page.locator("#toggle-abi"), hints = page.locator("#abi-signatures");
  const suggestions = page.locator(".abi-suggestion");
  const transfer = "transfer(address,uint256)";
  let answer;
  await page.route(origin + "/api/signatures?*", route => {
    requests.push(route.request().url().slice((origin + "/api/signatures?selectors=").length));
    return answer === null ? route.abort() : route.fulfill({json: answer});
  });
  const open = async (response, layouts = [layout]) => {
    answer = response;
    requests.length = 0;
    const data = {...artifact, layouts};
    await page.route(api, route => route.fulfill({json: {analysisMs: 1, artifact: data}}), {times: 1});
    await page.goto(origin + "/decompiler?source=" + source);
    await toggle.waitFor();
    assert.deepEqual(requests, []);
    await toggle.click();
    await page.waitForFunction(() => !document.querySelector("#abi-signatures").textContent.includes("正在查询"));
    assert.equal(await page.locator("#formal-code").textContent(), reading);
    return data;
  };

  await open({});
  assert.deepEqual(requests, [layout.selector]);
  assert.equal(await hints.textContent(), "");
  assert.equal(await suggestions.count(), 0);
  await open(null);
  assert.match(await hints.textContent(), /暂不可用/);
  assert.ok(await page.locator("#abi-rows").isVisible());

  // Mock dictionary answers independently of the server's Keccak check.
  const collision = "0x42966c68";
  await open({[collision]: ["burn(uint256)", "collate_propagate_storage(bytes16)"]},
    [{...layout, selector: collision, params: [head(20, 0, "unknown")]}]);
  assert.equal(await hints.locator("code").count(), 2);
  assert.match(await hints.textContent(), /碰撞/);
  assert.equal(await suggestions.count(), 0);

  for (const [signature, observed] of [
    ["conflict(bool,uint256)", params],
    ["nested((address,bytes),uint256)", params],
    ["fixed(address[2],uint256)", params],
    ["wrongShape(address[],uint256)", params],
    [transfer, [params[1]]],
    [transfer, [params[0], {...params[1], evidence: ["head", "conflict"]}]]
  ]) {
    await open({[layout.selector]: [signature]}, [{...layout, params: observed}]);
    assert.match(await hints.textContent(), /未补全/);
    assert.equal(await suggestions.count(), 0);
  }

  const array = {...params[1], kind: "array", candidate: "unknown[]", stride: 32,
    evidence: ["head", "base", "length", "index"]};
  await open({[layout.selector]: ["batch(address,uint256[])"]}, [{...layout, params: [params[0], array]}]);
  assert.equal(await suggestions.textContent(), "字典建议 uint256[]");

  // Width and byte layout can agree while source type names differ.
  // Never overwrite the observed types or equate unrelated widths.
  const width = {...params[0], bits: 160, evidence: ["head", "mask"]};
  const byteTail = {...params[1], kind: "bytes", candidate: "bytes", stride: 1,
    evidence: ["head", "base", "length", "copy"]};
  await open({[layout.selector]: ["write(uint160,string)"]}, [{...layout, params: [width, byteTail]}]);
  assert.deepEqual(await suggestions.allTextContents(), ["字典建议 uint160", "字典建议 string"]);
  assert.deepEqual(await page.locator("#abi-rows code").allTextContents(), ["address", "bytes"]);
  assert.match(await page.locator("#abi-rows").textContent(), /也兼容 uint160.*也兼容 string/);
  await open({[layout.selector]: ["write(uint128,string)"]}, [{...layout, params: [width, byteTail]}]);
  assert.equal(await suggestions.count(), 0);
  const signed = {...params[0], candidate: "int24", bits: 24, evidence: ["head", "signextend"]};
  const fixed = {...params[1], candidate: "bytes4", bits: 32, evidence: ["head", "leftAligned", "validated"]};
  await open({[layout.selector]: ["call(int24,bytes4)"]}, [{...layout, params: [signed, fixed]}]);
  assert.doesNotMatch(await hints.textContent(), /未补全/);
  for (const sig of ["call(uint24,bytes4)", "call(int24,uint32)", "call(int24,bytes33)"]) {
    await open({[layout.selector]: [sig]}, [{...layout, params: [signed, fixed]}]);
    assert.match(await hints.textContent(), /未补全/);
  }
  const data = await open({[layout.selector]: [transfer]});
  assert.match(await page.locator("#abi-selector option").textContent(), /transfer/);
  assert.equal(await hints.locator("code").textContent(), transfer);
  assert.equal(await suggestions.textContent(), "字典建议 uint256");
  assert.deepEqual(await page.locator("#abi-rows code").allTextContents(), ["address", "unknown"]);
  assert.ok(await page.locator("#abi-layouts").evaluate(el => el.scrollWidth <= el.clientWidth));
  await toggle.click();
  await toggle.click();
  const download = page.waitForEvent("download");
  await page.locator("#download-json").click();
  assert.equal(await readFile(await (await download).path(), "utf8"), JSON.stringify(data));
  assert.deepEqual(requests, [layout.selector]);

  const many = Array.from({length: 65}, (_, n) => ({...layout, selector: "0x" + n.toString(16).padStart(8, "0")}));
  await open({[layout.selector]: [transfer]}, [...many, layout]);
  await page.locator("#abi-selector").selectOption(layout.selector);
  await hints.locator("code").waitFor();
  assert.deepEqual(requests, [many.slice(0, 64).map(x => x.selector).join(","),
    many[64].selector + "," + layout.selector]);
  assert.deepEqual(errors, []);
});

test("structured checkpoints require exact fixed-list and memory fee spans",
    {timeout: watchdog(30000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const api = origin + "/api/artifact";
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser);
  const code = page.locator("#formal-code");
  const load = async (artifact, bad = false) => {
    await page.route(api, route => route.fulfill({
      contentType: "application/json", body: JSON.stringify({analysisMs: 1, artifact})
    }), {times: 1});
    await page.goto(origin + "/decompiler?source=" + artifact.source);
    if (bad) {
      await page.locator("#artifact-progress").filter({hasText: "资源检查点与证书行不一致"}).waitFor({timeout: watchdog(2500)});
      assert.ok(await page.locator("#artifact-result").isHidden());
    } else await code.waitFor({timeout: watchdog(2500)});
  };

  // The two PUSH0s have equal prices and the same visible anchor.
  // Group the old single-price fixture too so this checks both producers.
  {
    const source = "0x5f5f3500";
    const {artifact} = await (await fetch(api, {method: "POST", body: source})).json();
    const {formal} = artifact;
    const text = formal.text.replace("@gas(2) @gas(2) ", "@gas(2, 2) ");
    const start = text.indexOf("@gas(2, 2) ") + 5;
    assert.ok(start > 5);
    const delta = formal.text.length - text.length;
    const mapping = artifact.mapping.map(loc => {
      const shift = loc.step === 0 ? 0 : delta;
      return {...loc, start: loc.start - shift, end: loc.end - shift};
    });
    const grouped = {...artifact, formal: {...formal, text}, mapping};
    await load(grouped);
    assert.equal(await code.textContent(), formal.reading);
    await page.locator("#toggle-gas").click();
    assert.equal(await code.textContent(), text);
    const prices = code.locator(".role-resource");
    assert.deepEqual(await prices.allTextContents(), ["2", "2"]);
    for (const pc of [0, 1]) {
      await prices.nth(pc).click();
      assert.equal(await page.locator("tr.linked").getAttribute("data-pc"), String(pc));
    }
    await load({...grouped, formal: {...formal, text: text.replace("@gas(2, 2)", "@gas(2, 4)")}}, true);
    for (const pos of [start, start + 1, start + 2]) {
      await load({...grouped, mapping: mapping.map(loc =>
        loc.step === 1 ? {...loc, start: pos, end: pos + 1} : loc)}, true);
    }
  }

  // Forwarding the result may remove the buffer update. Exercise the
  // single strict copy price using both explicit and deferred writers.
  {
    const source = "0x3d6000803e3d6000fd";
    const {artifact} = await (await fetch(api, {method: "POST", body: source})).json();
    const {formal} = artifact;
    const step = formal.certificate.rows.findIndex(row => row.opcode === 0x3e);
    const fee = "reply_range(3, 0, 0, x0, 3)";
    const start = formal.text.indexOf(fee);
    assert.ok(start > 0 && step === 3);
    const id = step + ".resource";
    const actual = artifact.mapping.find(loc => loc.id === id);
    const writer = artifact.mapping.find(loc => loc.step === step);
    const meter = actual ?? {...writer, id, role: "resource", start, end: start + fee.length,
      origins: writer.origins.map(x => ({...x, kind: "gas-checkpoint"}))};
    const mapped = actual ? artifact : {...artifact, mapping: [...artifact.mapping, meter]};
    await load(mapped);
    assert.equal(await code.textContent(), formal.reading);
    await page.locator("#toggle-gas").click();
    const node = code.locator('[data-occurrence="' + id + '"]');
    assert.equal(await node.textContent(), fee);
    await node.click();
    assert.equal(await page.locator("tr.linked").getAttribute("data-pc"), "4");
    for (const changed of ["reply_range(3, 1, 0, x0, 3)", "reply_range(3, 0, 1, x0, 3)",
        "reply_range(3, 0, 0, x0, 0)"]) {
      await load({...mapped, formal: {...formal, text: formal.text.replace(fee, changed)}}, true);
    }
  }

  // The folded exponent still pays for the exponent bytes. Both a
  // standalone price and a member of a price list use the same link.
  {
    const source = "0x5f3560a060020a60019003165f5260205ff3";
    const {artifact} = await (await fetch(api, {method: "POST", body: source})).json();
    const {formal} = artifact;
    const step = formal.certificate.rows.findIndex(row => row.opcode === 0x0a);
    const fee = "exponent(10, 160)";
    const start = formal.text.indexOf(fee);
    assert.ok(start > 0 && step >= 0);
    const id = step + ".resource";
    const actual = artifact.mapping.find(loc => loc.id === id);
    // Older producers map the still-visible EXP value instead.
    const value = artifact.mapping.find(loc => loc.step === step);
    const meter = actual ?? {...value, id, role: "resource", start, end: start + fee.length,
      origins: value.origins.map(x => ({...x, kind: "gas-checkpoint"}))};
    const mapped = actual ? artifact : {...artifact, mapping: [...artifact.mapping, meter]};
    await load(mapped);
    await page.locator("#toggle-gas").click();
    const node = code.locator('[data-occurrence="' + id + '"]');
    assert.equal(await node.textContent(), fee);
    await node.click();
    assert.equal(await page.locator("tr.linked").getAttribute("data-pc"), "6");
    await load({...mapped, formal: {...formal, text: formal.text.replace(fee, "exponent(12, 160)")}}, true);
  }

  for (const [source, pc, fee, ordinal] of [
    ["0x333480919052805160205260206020f3", 5, "memory(3, x1, 32, 0)", 0], // MSTORE
    ["0x333480919052805160205260206020f3", 7, "memory(3, x1, 32, 0)", 1], // MLOAD
    ["0x336000526004600060203960046020fd", 10, "memory(3, 32, 4, 3)", 0] // CODECOPY
  ]) {
    const {artifact} = await (await fetch(api, {method: "POST", body: source})).json();
    const {formal} = artifact;
    const step = formal.certificate.rows.findIndex(row => row.pc === pc);
    // The producer may link a deferred write directly to its resulting bytes.
    // Mock a resource link to that row's real, adjacent memory checkpoint.
    const prior = artifact.mapping.find(m => m.step === step - 1 && m.role === "resource");
    const start = ordinal ? formal.text.lastIndexOf(fee) : formal.text.indexOf(fee);
    assert.ok(start > 0);
    const id = step + ".resource";
    const meter = {id, step, role: "resource", precision: "direct", start, end: start + fee.length,
      readingStart: prior.readingStart, readingEnd: prior.readingEnd,
      origins: [{pc, hirIndex: pc, start: pc, end: pc + 1, kind: "gas-checkpoint"}]};
    const mapping = artifact.mapping.filter(m => m.id !== id);
    const mapped = {...artifact, mapping: [...mapping, meter]};
    await load(mapped);
    assert.equal(await code.textContent(), formal.reading);
    await page.locator("#toggle-gas").click();
    const node = code.locator('[data-occurrence="' + id + '"]');
    assert.equal(await node.textContent(), fee);
    await node.click();
    assert.equal(await page.locator("tr.linked").getAttribute("data-pc"), String(pc));
    await page.locator("#toggle-gas").click();
    await page.locator('[data-hir-index="' + pc + '"]').click();
    await page.locator("#origin-filter").selectOption("resource");
    assert.equal(await code.textContent(), formal.text);
    assert.equal(await code.locator(".role-resource.linked").textContent(), fee);

    for (const patch of [{start: start + 1}, {end: meter.end - 1}, {readingStart: meter.readingStart + 1},
      {step: prior.step, origins: prior.origins}])
      await load({...artifact, mapping: [...mapping, {...meter, ...patch}]}, true);
    if (ordinal) {
      // The previous MSTORE pays the same amount on the same interval, but
      // the DUP checkpoint between them must precede this MLOAD.
      const first = formal.text.indexOf(fee);
      assert.ok(first < start);
      await load({...artifact, mapping: [...mapping, {...meter, start: first, end: first + fee.length}]}, true);
    }
    for (const wrong of [fee.replace("(3,", "(4,"), fee.replace(/, [03]\)$/, pc === 10 ? ", 0)" : ", 3)"),
      ...(pc === 10 ? [] : [fee.replace(", 32,", ", 31,")])]) {
      const text = formal.text.slice(0, start) + wrong + formal.text.slice(meter.end);
      await load({...mapped, formal: {...formal, text}}, true);
    }
  }
});

test("SSA language exports show conditional message calls and dynamic fees", {timeout: watchdog(45000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser);
  const errors = [];
  page.on("pageerror", err => errors.push(err.message));
  const code = page.locator("#formal-code");
  const cases = [
    ["0x5f355b8015600f57600190036002565b5f5260205ff3", "loop"],
    ["0x5f3580156014575b8015601457600190036007565b5f5260205ff3", "loop"],
    ["0x363d3d373d3d3d363d73" + "11".repeat(20) + "5af43d82803e903d91602b57fd5bf3", "evm.delegatecall_into"],
    ["0x5f355f3560020a5f5260205ff3", "evm.exp"],
    ["0x345000", "evm.callvalue"],
    ["0x346007575f5ffd5b00", "revert"],
    ["0x5f5f5ff000", "evm.create_from"],
    ["0x5f5f5f5ff500", "evm.create2_from"],
    ["0x5fff", "evm.selfdestruct"],
    ["0x5000", "evm.stack_underflow"],
    ["0x3460805260206080fd", "pack_bytes"],
    ["0x34515f5260205ff3", "pack_bytes<uint256>(0)"],
    ["0x345f5233515f5260205ff3", "unpack_bytes<uint256>"],
    ["0x345f52601f5f60015e60205ff3", "overlay"],
    ["0x60205f5f333c60205ff3", "evm.accountCode"],
    ["0x" + (await readFile(core + fixture, "utf8")).trim(), "evm.sstore"],
  ];
  for (const [source, operation] of cases) {
    const response = page.waitForResponse(origin + "/api/artifact");
    await page.goto(origin + "/decompiler?source=" + source);
    const {artifact} = await (await response).json();
    assert.equal(artifact.formal.certificate.kind, "structured");
    await page.waitForFunction(part => document.querySelector("#formal-code").textContent.includes(part), operation);
    assert.equal(await code.textContent(), artifact.formal.reading);
    assert.doesNotMatch(artifact.formal.text, /evm\.(?:mload|mstore8?|mcopy|msize|\w+copy|\w+\.memory)\(/);
    const hit = code.locator("[data-occurrence]").filter({hasText: operation}).last();
    await hit.click();
    assert.ok(await page.locator("#origin-links button").count() > 0);
    await page.locator("#toggle-gas").click();
    assert.equal(await code.textContent(), artifact.formal.text);
    assert.ok(artifact.formal.text.startsWith('evm-lang osaka message evm64\n@code(hex"' + source.slice(2) + '")'));
    if (operation === "evm.exp") assert.match(artifact.formal.text, /exponent\(/);
    if (operation === "evm.delegatecall_into") {
      assert.match(artifact.formal.reading, /slice\(evm\.returndata\(\),/);
      assert.match(artifact.formal.text, /reply_range\(/);
    }
    if (operation === "pack_bytes<uint256>(0)") {
      assert.match(artifact.formal.text, /memory\(3, x0, 32, 0\)/);
      assert.ok(!artifact.formal.reading.includes("unpack_bytes"));
    }
    if (operation === "pack_bytes") {
      assert.match(artifact.formal.text, /memory\(3, 128, 32, 0\)/);
      assert.ok(!artifact.formal.reading.includes("evm.mstore"));
    }
  }
  assert.deepEqual(errors, []);
});

test("the counter test, memory read and next index keep their instruction links",
    {timeout:watchdog(30000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath:process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport:{width:390,height:800}});
  const errors = [];
  page.on("pageerror", e => errors.push(e.message));
  const source = "0x5f5b60016040510381101561001957805f55600101610001565b5000";
  const response = page.waitForResponse(origin + "/api/artifact");
  await page.goto(origin + "/decompiler?source=" + source);
  const {artifact} = await (await response).json();
  const code = page.locator("#formal-code");
  await code.waitFor();
  const {reading,text,certificate:{rows}} = artifact.formal;
  assert.ok(reading.includes("while (x1 < (abi.cursor(buffer) - 1)) {"));
  assert.ok(text.includes("@gas(3, 3, 3, 8) x1 = (1 + x1)"));
  for (const gas of [false,true]) {
    if (gas) await page.locator("#toggle-gas").click();
    assert.equal(await code.textContent(), gas ? text : reading);
    for (const [pc,role,expected] of [
      [6, "value", "abi.cursor(buffer)"],
      [14, "statement", "(x1 < (abi.cursor(buffer) - 1))"],
      [20, "value", "(1 + x1)"],
      ...(gas ? [[24, "resource", "8"]] : [])
    ]) {
      const hit = artifact.mapping.find(m => rows[m.step].pc === pc && m.role === role);
      const term = code.locator('[data-occurrence="' + hit.id + '"]');
      assert.equal(await term.textContent(), expected);
      await term.press("Enter");
      assert.equal(await page.locator('#physical-rows [data-pc="' + pc + '"].linked').count(), 1);
      await page.locator("#close-source").click();
    }
  }
  assert.deepEqual(errors, []);
});

test("a shared decoder keeps both paid failure paths at the caller's single revert",
    {timeout:watchdog(30000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const api = origin + "/api/artifact";
  const browser = await chromium.launch({executablePath:process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser);
  const errors = [];
  page.on("pageerror", e => errors.push(e.message));
  const code = page.locator("#formal-code"), progress = page.locator("#artifact-progress");

  // Eight return addresses reuse a two-word decoder. The CALLER branch
  // in the second program moves the same bindings one level deeper.
  for (const [source, indent, pcs] of [
    ["0x365f5f376032602d8080808080805b343615602a578060200190516021575f5ffd5b5180602a575f5ffd5b90565b50600e565b00", "", [32,41]],
    ["0x33600557005b365f5f37603860338080808080805b3436156030578060200190516027575f5ffd5b51806030575f5ffd5b90565b506014565b00", "  ", [38,47]]
  ]) {
    const reply = page.waitForResponse(api);
    await page.goto(origin + "/decompiler?source=" + source);
    const {artifact} = await (await reply).json();
    assert.equal(artifact.source, source);
    const {reading, text, certificate:{functions:[def], rows}} = artifact.formal;
    assert.equal(def.calls.length, 8);
    const body = reading.slice(def.body.readingStart, def.body.readingEnd);
    assert.equal(body.match(/\(0, false\)/g)?.length, 2);
    const exits = artifact.mapping.filter(m => m.role === "statement" && rows[m.step].opcode === 0xfd);
    for (const call of def.calls) {
      const pair = exits.filter(m => m.start === text.indexOf('revert hex""', call.end));
      assert.deepEqual(pair.map(m => m.origins[0].pc), pcs);
      assert.ok(pair.every(m => m.readingStart === reading.indexOf('revert hex""', call.readingEnd)));
    }
    const first = def.calls[0];
    const [,value,flag] = /let \((x\d+), (x\d+)\) = $/.exec(reading.slice(0, first.readingStart));
    assert.ok(reading.startsWith(';\n' + indent + 'if !(' + flag + ') { revert hex"" };', first.readingEnd));
    await page.locator('#artifact[aria-busy="false"]').waitFor();
    assert.equal(await progress.textContent(), "");
    assert.ok(await code.isVisible());
    assert.equal(await code.textContent(), reading);
    await page.locator("#toggle-gas").click();
    assert.equal(await code.textContent(), text);

    const reject = async (edit, message) => {
      const changed = structuredClone(artifact);
      edit(changed);
      await page.route(api, route => route.fulfill({json:{analysisMs:1,artifact:changed}}), {times:1});
      const sent = page.waitForResponse(api);
      await page.locator("#raw-lookup .submit").click();
      await sent;
      await progress.filter({hasText:message}).waitFor();
      assert.ok(await page.locator("#artifact-result").isHidden());
    };
    const [a,b] = exits.slice(0, 2).map(m => artifact.mapping.indexOf(m));
    for (const i of [a,b]) await reject(x => x.mapping.splice(i,1), "短路检查");
    await reject(x => { x.mapping[b].origins = x.mapping[a].origins; }, "短路检查");
    // Equal PUSH0 prices still belong to different failure leaves.
    await reject(({mapping}) => {
      const fee = i => mapping.find(m => m.id === (mapping[i].step - 1) + ".resource");
      const {start,end,readingStart,readingEnd} = fee(a);
      Object.assign(fee(b), {start,end,readingStart,readingEnd});
    }, "短路检查");
    await reject(x => { x.formal.text = text.replace("@gas(2, 2) (0, false)", "@gas(2, 3) (0, false)"); }, "资源检查点");
    await reject(({formal}) => {
      for (const key of ["reading","text"])
        formal[key] = formal[key].replace("if !(" + flag + ")", "if !(" + value + ")");
    }, "函数声明、调用位置与正文不一致");
  }
  assert.deepEqual(errors, []);
});

test("adjacent guards require the complete ordered prices and both physical failures",
    {timeout:watchdog(45000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const api = origin + "/api/artifact";
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport:{width:320, height:760}});
  const errors = [];
  page.on("pageerror", e => errors.push(e.message));
  const code = page.locator("#formal-code");
  for (const [source, op, pcs, terminal, amount] of [
    ["0x365b34610015575b6020811015610019575b5f55005b5f5ffd5b5f5ffd", "||", [24,28], "revert", "field"],
    ["0x365b341561000f575f5f5f5e5f5ffd5b6020811015610020575f5f5f5e5f5ffd5b5f5500", "&&", [14,31], "revert", "0"],
    ["0x365b341561000e575f805e5f5ffd5b602081101561001e575f805e5f5ffd5b5f5500", "&&", [13,29], "revert", "x0"],
    ["0x365b341561000e575f5f525f5ffd5b602081101561001e575f5f525f5ffd5b5f5500", "&&", [13,29], "revert"],
    ["0x365b3415610016575b6020811015610018575b5f55005bfe5bfe", "||", [23,25], "invalid"],
    ["0x365b341561000957fe5b602081101561001457fe5b5f5500", "&&", [8,19], "invalid"]
  ]) {
    const reply = page.waitForResponse(api);
    await page.goto(origin + "/decompiler?source=" + source);
    const {artifact} = await (await reply).json();
    const {text,reading,certificate:{rows}} = artifact.formal;
    const jumps = artifact.mapping.filter(m => m.role === "statement" && rows[m.step].opcode === 0x57);
    const exits = artifact.mapping.filter(m => m.role === "statement" && pcs.includes(rows[m.step].pc));
    assert.equal(jumps.length, 2);
    assert.equal(exits.length, 2);
    assert.deepEqual(exits.map(m => rows[m.step].pc), pcs);
    assert.equal(exits[0].start, exits[1].start);
    assert.equal(exits[0].readingStart, exits[1].readingStart);
    await code.waitFor();
    assert.equal(await code.textContent(), reading);
    await inspectToken(page, code, op, reading.indexOf(op));
    const labels = ["左侧失败 · PC " + pcs[0], "右侧失败 · PC " + pcs[1]];
    const targets = page.locator("#term-inputs button");
    assert.deepEqual(await targets.allTextContents(), labels);
    assert.match(await page.locator("#term-summary").textContent(), /跳过右侧的判断和费用/);
    assert.match(await page.locator("#term-rule").textContent(), op === "&&" ? /左侧为真/ : /左侧为假/);
    await targets.last().click();
    const linked = page.locator("#physical-rows .linked");
    assert.equal(await linked.getAttribute("data-pc"), String(pcs[1]));
    await page.locator("#occurrence-links .guard-link").first().click();
    assert.equal(await linked.getAttribute("data-pc"), String(pcs[0]));
    await page.locator("#close-source").click();
    await page.locator("#toggle-gas").click();
    assert.equal(await code.textContent(), text);
    await inspectToken(page, code, terminal, exits[0].start);
    assert.deepEqual(await targets.allTextContents(), labels);
    await page.keyboard.press("Escape");
    await page.evaluate(() => getSelection().removeAllRanges());

    const copy = artifact.mapping.filter(m => rows[m.step].opcode === 0x5e);
    if (copy.length) {
      await code.locator('[data-occurrence="' + copy[0].id + '"]').press("Enter");
      assert.deepEqual(await page.locator("#occurrence-links .guard-link").allTextContents(), labels);
      await page.locator("#close-source").click();
    }

    const reject = async change => {
      const edit = structuredClone(artifact);
      change(edit);
      await page.route(api, route => route.fulfill({json:{analysisMs:1, artifact:edit}}), {times:1});
      const sent = page.waitForResponse(api);
      await page.locator("#raw-lookup .submit").click();
      await sent;
      await page.locator("#artifact-progress").filter({hasText:/短路检查|资源检查点|位置不一致|正文与正式文本不一致/}).waitFor();
      assert.ok(await page.locator("#artifact-result").isHidden());
    };
    await reject(a => a.mapping.splice(artifact.mapping.indexOf(exits[1]), 1));
    await reject(a => { a.mapping = a.mapping.filter(m => !pcs.includes(rows[m.step].pc)); });
    await reject(a => { a.mapping[artifact.mapping.indexOf(exits[1])].origins = exits[0].origins; });
    // Swapping source rows together with their origins would give the
    // two buttons opposite meanings while preserving the price strings.
    await reject(a => {
      const [left, right] = exits.map(loc => a.mapping[artifact.mapping.indexOf(loc)]);
      const r = a.formal.certificate.rows;
      [r[left.step],r[right.step]] = [r[right.step],r[left.step]];
      [left.origins,right.origins] = [right.origins,left.origins];
    });
    await reject(a => a.mapping[artifact.mapping.indexOf(jumps[0])].origins.pop());
    await reject(a => { a.formal.reading = reading.replace(" >= 32)", " >= 33)"); });
    await reject(a => {
      const wrong = op === "&&" ? "||" : "&&";
      a.formal.text = text.replace(op, wrong);
      a.formal.reading = reading.replace(op, wrong);
    });
    if (terminal === "revert") {
      // Even after shifting every subsequent formal coordinate, adding
      // or deleting the exit's own memory token must break the pairing.
      const token = ", memory(0, 0, 0, 0)", end = exits[0].start - 2;
      const remove = text.slice(end - token.length, end) === token;
      await reject(a => {
        const delta = remove ? -token.length : token.length;
        a.formal.text = (remove ? text.slice(0, end + delta) : text.slice(0, end) + token) + text.slice(end);
        for (const link of a.mapping) {
          if (link.start > end) link.start += delta;
          if (link.end > end) link.end += delta;
        }
      });
    }
    if (text.includes("memory(0, 0, 0, 0)")) {
      const writers = artifact.mapping.filter(m => m.origins[0]?.kind === "byte-writer");
      assert.equal(writers.length, 2);
      await reject(a => a.mapping.splice(artifact.mapping.indexOf(writers[0]), 1));
      await reject(a => a.mapping[artifact.mapping.indexOf(writers[1])].readingStart--);
      await reject(a => { a.formal.text = text.replace("memory(0, 0,", "memory(0, 1,"); });
    } else if (amount === "field") {
      assert.ok(text.includes("evm.callvalue() != @gas(3, 10) 0"));
      assert.ok(reading.includes("(evm.callvalue() != 0) || (x0 >= 32)"));
      await reject(a => {
        a.formal.text = text.replace(" != ", " == ");
        a.formal.reading = reading.replace(" != ", " == ");
      });
    } else if (terminal === "revert") {
      // The two MCOPY charges have distinct steps but share one complete token.
      assert.equal(copy.length, 2);
      assert.equal(copy[0].start, copy[1].start);
      assert.equal(text.slice(copy[0].start, copy[0].end), "ranges(3, 0, 0, " + amount + ", 3)");
      await reject(a => a.mapping.splice(artifact.mapping.indexOf(copy[0]), 1));
      await reject(a => a.mapping[artifact.mapping.indexOf(copy[1])].readingEnd--);
      await reject(a => {
        const [i,j] = copy.map(loc => artifact.mapping.indexOf(loc));
        [a.mapping[i],a.mapping[j]] = [a.mapping[j],a.mapping[i]];
      });
      await reject(a => { a.formal.text = text.replace("ranges(3, 0,", "ranges(3, 1,"); });
      if (amount === "x0") await reject(a => { a.formal.text = text.replace(", x0, 3)", ", x1, 3)"); });
      await reject(a => { a.formal.text = text.replace(", 10)", ", 11)"); });
    }
  }
  assert.deepEqual(errors, []);
});

test("field comparisons follow the actual packed word, mask and return target",
    {timeout:watchdog(45000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const api = origin + "/api/artifact";
  const browser = await chromium.launch({executablePath:process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport:{width:390, height:844}});
  const code = page.locator("#formal-code");
  const mask = "73" + "ff".repeat(20) + "16";
  const packed = "cast<address>((x1 >> 8))";
  const returned = "((3 <= x2) || (x2 <= 1))";
  const samples = [
    // DIV by 256 and SHR by eight yield the same reading. The source
    // operation and its price remain distinct.
    ["365f546101009004" + mask + "3314610027575f5ffd5b801515610032575f5ffd5b5f5500", packed, 4, "5"],
    ["365f5460081c" + mask + "3314610025575f5ffd5b801515610030575f5ffd5b5f5500", packed, 0x1c, "3"],
    ["365f5433600160a060020a03908116911614610019575f5ffd5b801515610024575f5ffd5b5f5500", "cast<address>(x1)"],
    // The earlier caller, empty range and reloaded word keep
    // different operation sites, even when the reading reuses them.
    ["36335f5533321461000e575f5ffd5b801515610019575f5ffd5b5f5500", "(evm.origin() == x1)"],
    ["36335f52608051600160a060020a03163314610019575f5ffd5b801515610024575f5ffd5b5f5500",
      "cast<address>(0)"],
    ["36365f5f37608051600155608051600255608051600355608051600455608051600160a060020a03163314610032575f5ffd5b80151561003d575f5ffd5b5f5500",
      "cast<address>(x2)"],
    ["365f5433031561000d575f5ffd5b801515610018575f5ffd5b5f5500", "(evm.caller() == x1)"],
    ["365f5433181561000d575f5ffd5b801515610018575f5ffd5b5f5500", "(evm.caller() == x1)"],
    ["365b34151561003f575b60208110151561003f575b61001c61002a565b600181111561003f575b5f55005b600435806003111561003f579063ffffffff16565b5f5ffd", returned],
    ["365b341515610040575b602081101515610040575b61001c61002a565b6001811115610040575b5f55005b6004358060031115610040579060010160019003565b5f5ffd", returned]
  ];
  for (const [src, phrase, operation, price] of samples) {
    const reply = page.waitForResponse(api);
    await page.goto(origin + "/decompiler?source=0x" + src);
    const {artifact} = await (await reply).json();
    const {text, reading, certificate:{rows}} = artifact.formal;
    await code.waitFor();
    assert.equal(await code.textContent(), reading);
    assert.ok(reading.includes(phrase));
    const op = phrase === returned ? "||" : "&&";
    const exits = artifact.mapping.filter(m => m.role === "statement" && rows[m.step].opcode === 0xfd).slice(-2);
    assert.equal(exits.length, 2);
    const labels = exits.map((m, i) => (i ? "右侧" : "左侧") + "失败 · PC " + rows[m.step].pc);
    await inspectToken(page, code, op, reading.lastIndexOf(op));
    assert.deepEqual(await page.locator("#term-inputs button").allTextContents(), labels);
    await page.keyboard.press("Escape");
    await page.evaluate(() => getSelection().removeAllRanges());
    await page.locator("#toggle-gas").click();
    assert.equal(await code.textContent(), text);
    const reject = async change => {
      const bad = structuredClone(artifact);
      change(bad);
      await page.route(api, route => route.fulfill({json:{analysisMs:1, artifact:bad}}), {times:1});
      await page.reload();
      await page.locator("#artifact-progress").filter({hasText:/短路检查|资源检查点|位置不一致/}).waitFor();
      assert.ok(await page.locator("#artifact-result").isHidden());
    };
    if (operation) {
      const step = rows.findIndex(r => r.opcode === operation);
      const value = artifact.mapping.find(m => m.step === step && m.role === "value");
      const cost = artifact.mapping.find(m => m.step === step && m.role === "resource");
      assert.equal(text.slice(value.start, value.end), "(x1 >> 8)");
      assert.equal(text.slice(cost.start, cost.end), price);
      await reject(({formal}) => {
        for (const view of ["text", "reading"])
          formal[view] = formal[view].replace("x1 >> 8", "x1 >> 9");
      });
      await reject(({mapping}) => { mapping[artifact.mapping.indexOf(value)].precision = "conservative"; });
    } else if (phrase === returned) {
      // An otherwise valid JUMPDEST is no evidence for the computed
      // destination. Replace the saved address with the callee's PUSH.
      await reject(({formal, mapping}) => {
        const r = formal.certificate.rows;
        const i = r.findIndex(row => row.opcode === 0x56);
        const use = step => mapping.find(m => m.step === step && m.role === "resource");
        r[i-2] = r[i-1];
        use(i-2).origins = use(i-1).origins;
      });
    } else if (phrase === "(evm.origin() == x1)") {
      await reject(({formal}) => {
        for (const view of ["text", "reading"])
          formal[view] = formal[view].replace("let x1 = evm.caller()", "let x1 = evm.origin()");
      });
    } else if (phrase === "cast<address>(0)" || phrase === "cast<address>(x2)") {
      await reject(({formal}) => {
        for (const view of ["text", "reading"])
          formal[view] = formal[view].replace(phrase, phrase.replace(/0|2/, "1"));
      });
      const reads = artifact.mapping.filter(m => m.role === "resource" && rows[m.step].opcode === 0x51);
      const last = reads.at(-1);
      assert.equal(text.slice(last.start, last.end), "memory(3, 128, 32, 0)");
      await reject(({formal}) => {
        formal.text = text.slice(0, last.start) + "memory(3, 129, 32, 0)" + text.slice(last.end);
      });
    } else if (text.includes("exponent(10, 160)")) {
      await reject(({formal}) => { formal.text = text.replace("exponent(10, 160)", "exponent(10, 159)"); });
    }
  }
});

test("forwarded guard operands and prices follow a return to a second pair",
    {timeout:watchdog(45000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const api = origin + "/api/artifact";
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser, {viewport:{width:390, height:844}});
  const code = page.locator("#formal-code");
  const samples = [
    ["365f5473ffffffffffffffffffffffffffffffffffffffff163314610022575f5ffd5b80151561002d575f5ffd5b5f5500", "cast<address>(x1)", "cast<address>(x0)"],
    ["365f54331461000c575f5ffd5b801515610017575f5ffd5b5f5500", "x1) &&", "x0) &&"],
    ["365f54600101331461000f575f5ffd5b80151561001a575f5ffd5b5f5500", "(1 + x1)", "(1 - x1)"],
    ["36341561000a575f5ffd5b6020811015610017575f5ffd5b60043580600311610026575f5ffd5b60018111610032575f5ffd5b5f5500", "((3 > x2) && (x2 > 1))"],
    // The second test returns via SWAP1, JUMP. Both failures land on
    // the same REVERT, but still have separate links and separate fees.
    ["365b341515610039575b602081101515610039575b61001c61002a565b6001811115610039575b5f55005b60043580600311156100395790565b5f5ffd", "((3 <= x2) || (x2 <= 1))"]
  ];
  for (const [src, pattern, changed] of samples) {
    const reply = page.waitForResponse(api);
    await page.goto(origin + "/decompiler?source=0x" + src);
    const {artifact} = await (await reply).json();
    const {text, reading, certificate:{rows}} = artifact.formal;
    const first = reading.indexOf(pattern);
    assert.ok(first >= 0);
    await code.waitFor();
    assert.equal(await code.textContent(), reading);
    const op = reading.includes("||") ? "||" : "&&";
    const exits = artifact.mapping.filter(m => m.role === "statement" && rows[m.step].opcode === 0xfd).slice(-2);
    assert.equal(exits.length, 2);
    const labels = exits.map((m, i) => (i ? "右侧" : "左侧") + "失败 · PC " + rows[m.step].pc);
    for (const full of [false, true]) {
      if (full) await page.locator("#toggle-gas").click();
      assert.equal(await code.textContent(), full ? text : reading);
      await inspectToken(page, code, op, (full ? text : reading).lastIndexOf(op));
      assert.deepEqual(await page.locator("#term-inputs button").allTextContents(), labels);
      await page.keyboard.press("Escape");
      await page.evaluate(() => getSelection().removeAllRanges());
    }
    const reject = async edit => {
      const bad = structuredClone(artifact);
      edit(bad);
      await page.route(api, route => route.fulfill({json:{analysisMs:1, artifact:bad}}), {times:1});
      await page.reload();
      await page.locator("#artifact-progress").filter({hasText:/短路检查|资源检查点|位置不一致/}).waitFor();
      assert.ok(await page.locator("#artifact-result").isHidden());
    };
    if (changed) {
      // Keep both projections consistent. Alter only a local or an
      // operator, leaving the byte lengths and the prices untouched.
      await reject(({formal}) => {
        formal.reading = reading.replace(pattern, changed);
        formal.text = text.replace(pattern, changed);
        assert.notEqual(formal.text, text);
      });
      if (pattern.startsWith("cast")) await reject(({mapping}) => {
        const value = mapping.find(m => m.role === "value" && m.readingStart === first);
        value.precision = "conservative";
      });
    } else {
      if (op === "||") await reject(({formal, mapping}) => {
        // Substitute the callee's PUSH for the saved return address,
        // including its origin. Both instructions cost three gas.
        const rows = formal.certificate.rows;
        const call = rows.findIndex(row => row.opcode === 0x56);
        const use = i => mapping.find(loc => loc.step === i && loc.role === "resource");
        assert.equal(rows[call - 2].opcode, 0x61);
        assert.equal(rows[call - 1].opcode, 0x61);
        rows[call - 2] = rows[call - 1];
        use(call - 2).origins = use(call - 1).origins;
      });
      const prefix = artifact.mapping.filter(m => m.role === "resource" &&
        m.readingStart === first && m.readingEnd === first + pattern.length);
      assert.equal(prefix.length, op === "||" ? 5 : 4);
      await reject(({mapping}) => { mapping[artifact.mapping.indexOf(prefix[0])].readingStart++; });
      await reject(({formal}) => {
        const i = prefix.at(-1).start;
        formal.text = text.slice(0, i) + "2" + text.slice(i + 1);
      });
    }
  }
});

test("Router02 loads both complete projections and links its source with no RPC",
    {timeout: watchdog(60000)}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await readerPage(browser);
  const errors = [];
  page.on("pageerror", err => errors.push(err.message));
  const source = "0x" + (await readFile(core + "Tests/Fixtures/router02.hex", "utf8")).trim();
  await page.goto(origin + "/decompiler?source=0x00");
  const code = page.locator("#formal-code");
  await code.waitFor();
  await page.locator("#raw-source").fill(source);
  const response = page.waitForResponse(origin + "/api/artifact");
  await page.locator("#raw-lookup .submit").click();
  assert.ok((await response).ok());
  await page.waitForFunction(() => document.querySelector("#section-select").value === "arm-0");
  // The JSON is larger than Chromium's inspector response cache. Check
  // the actual download that the reader exposes to its users.
  const download = page.waitForEvent("download");
  await page.locator("#download-json").click();
  const artifact = JSON.parse(await readFile(await (await download).path(), "utf8"));
  assert.equal(artifact.formal.status, "certified");
  assert.equal(artifact.source, source);
  assert.equal(new Set(artifact.mapping.map(row => row.step)).size, artifact.formal.certificate.rows.length);
  assert.match(await page.locator("#artifact-time").textContent(), /[1-9][\d,]* 毫秒/);
  const scopes = page.locator("#section-select"), actions = page.locator("#section-jump");
  const entries = artifact.layouts.filter(item => item.branch);
  const defs = artifact.formal.certificate.functions;
  assert.equal(entries.length, 24);
  assert.ok(defs.length && defs.every(def => def.calls.length >= 2));
  assert.equal(await scopes.inputValue(), "arm-0");
  const excerpt = await code.textContent();
  const arm = entries[0].branch;
  const original = Buffer.from(artifact.formal.reading).subarray(arm.readingStart, arm.readingEnd).toString();
  assert.equal(excerpt.replace(/^ +/gm, ""), original.replace(/^ +/gm, ""));
  assert.ok(excerpt.length < artifact.formal.reading.length / 4);
  const reason = "UniswapV2Router: EXPIRED";
  await page.locator("#outline-toggle").click();
  const failures = page.locator('#outline-options button[data-group="fail"]');
  await failures.click();
  const scope = await page.locator("#section-outline").boundingBox(), pane = await code.boundingBox();
  assert.ok(scope.x + scope.width <= pane.x + 1 && Math.abs(scope.y - pane.y) <= 1);
  assert.match(await page.locator("#outline-note").textContent(), /语法线索/);
  const empty = page.locator("#outline-rows button").first();
  const merged = "!(((evm.callvalue() == 0) && ((x0 - 4) >= 192)))";
  const gate = "if " + merged + ' { revert hex"" };';
  assert.ok(excerpt.startsWith(gate));
  assert.equal(await empty.locator(".guard-condition").textContent(), merged);
  assert.equal(await empty.locator(".guard-direction").textContent(), "if 条件为真");
  const physical = Buffer.from(artifact.formal.text).subarray(arm.start, arm.end).toString();
  const paidGate = "if !(((@gas(1) evm.callvalue() == @gas(3, 3, 3, 10) 0) && " +
    '@gas(1, 2, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 10) ((x0 - 4) >= 192))) { @gas(3, 3) revert hex"" };';
  assert.ok(physical.startsWith(paidGate));
  const firstRows = artifact.mapping.filter(loc => loc.start >= arm.start && loc.end <= arm.start + paidGate.length);
  const jumps = firstRows.filter(loc => loc.role === "statement");
  const row = loc => artifact.formal.certificate.rows[loc.step];
  assert.deepEqual(jumps.map(loc => row(loc).pc), [481, 485, 504, 508]);
  assert.deepEqual(jumps.map(loc => row(loc).opcode), [0x57, 0xfd, 0x57, 0xfd]);
  const beforeFailure = exit => firstRows.filter(loc => exit.step - 2 <= loc.step && loc.step < exit.step);
  const fees = [beforeFailure(jumps[1]), beforeFailure(jumps[3])];
  assert.deepEqual(fees.map(group => group.map(loc => row(loc).pc)), [[482,484],[505,507]]);
  assert.deepEqual(fees.map(group => group.map(loc => loc.start - arm.start)), [0,1].map(() =>
    [paidGate.lastIndexOf("@gas") + 5, paidGate.lastIndexOf("@gas") + 8]));
  await inspectToken(page, code, "&&", excerpt.indexOf("&&"));
  assert.match(await page.locator("#term-rule").textContent(), /左侧为真.*右侧的 @gas/);
  assert.equal(await page.locator("#term-example").textContent(), "左侧 (evm.callvalue() == 0)\n右侧 ((x0 - 4) >= 192)");
  assert.deepEqual(await page.locator("#term-inputs button").allTextContents(), ["左侧失败 · PC 485","右侧失败 · PC 508"]);
  await page.keyboard.press("Escape");
  await page.evaluate(() => getSelection().removeAllRanges());
  const revert = page.locator("#outline-rows button").filter({hasText:reason}).first();
  const condition = await revert.locator(".guard-condition").textContent();
  assert.ok(excerpt.includes(condition + " || revert "));
  assert.match(await revert.locator(".guard-direction").textContent(), /为假/);
  await revert.click();
  assert.equal(await page.evaluate(() => CSS.highlights.get("section-target")
    .values().next().value.toString()), "revert");
  assert.equal(await code.textContent(), excerpt);
  // Repeated error payloads have different occurrence ids. Restore the
  // precise use while the price projection changes the line numbers.
  const currentId = () => page.evaluate(() => CSS.highlights.get("section-target")
    .values().next().value.startContainer.parentElement.closest(".occurrence").dataset.occurrence);
  const id = await currentId();
  await page.locator("#toggle-gas").click();
  assert.equal(await currentId(), id);
  assert.equal(await revert.getAttribute("aria-current"), "location");
  await page.locator("#toggle-gas").click();
  assert.equal(await currentId(), id);
  assert.equal(await code.textContent(), excerpt);
  const viewport = page.viewportSize();
  await page.setViewportSize({width:390, height:844});
  await empty.click();
  await page.locator("#toggle-gas").click();
  assert.ok(await code.evaluate(el => {
    const word = CSS.highlights.get("section-target").values().next().value.getBoundingClientRect();
    const pane = el.getBoundingClientRect();
    return word.left >= pane.left && word.right <= pane.right && word.top >= pane.top && word.bottom <= pane.bottom;
  }));
  await code.evaluate(el => el.scrollTo(0, el.scrollHeight));
  await page.locator("#toggle-gas").click();
  assert.ok(await code.evaluate(el => el.scrollTop > el.clientHeight));
  await page.setViewportSize(viewport);
  await revert.click();
  await page.locator("#outline-toggle").click();
  const error = actions.locator("option").filter({hasText:"错误消息 · " + reason}).first();
  assert.ok(await actions.locator("option").filter({hasText:"回滚 · " + reason}).count() > 0);
  const errorName = /行 · f(\d+) ·/.exec(await error.textContent())[1];
  const errorDef = defs.find(def => def.id === Number(errorName));
  const callIndex = errorDef.calls.findIndex(use => arm.start <= use.start && use.end <= arm.end);
  const call = errorDef.calls[callIndex];
  const pointAtCall = await termPoint(code, "f" + errorName + "(");
  await page.mouse.move(pointAtCall.x, pointAtCall.y);
  await page.locator("#term-summary").filter({hasText:reason}).waitFor({timeout:watchdog(2500)});
  assert.match(await page.locator("#term-summary").textContent(), /语法线索.*处调用/);
  assert.match(await page.locator("#term-example").textContent(), /^x0: bytes ← buffer/);
  await page.keyboard.press("Escape");
  await actions.selectOption(await error.getAttribute("value"));
  assert.equal((await code.textContent()).split('ascii"' + reason + '"').length, 3);
  // The window still pays for four separate stores. The three address
  // values can be nested on screen, each with its own original anchor.
  const offsetNodes = await code.locator(".role-value").evaluateAll(nodes =>
    nodes.filter(n => n.textContent.includes("(x1 + ")).map(n => [n.dataset.occurrence, n.textContent]));
  const nested = offsetNodes[0]?.[1].startsWith("(((");
  assert.deepEqual(offsetNodes.map(([, text]) => text), nested ?
    ["(((x1 + 4) + 32) + 32)", "((x1 + 4) + 32)", "(x1 + 4)"] :
    ["(x1 + 4)", "(x1 + 36)", "(x1 + 68)"]);
  await page.locator("#toggle-gas").click();
  const stores = (await code.locator(".role-resource").allTextContents()).filter(t => t.startsWith("memory("));
  assert.deepEqual(stores, [1, 2, 3, 4].map(i => "memory(3, x" + i + ", 32, 0)"));
  for (const [i, [key, text]] of offsetNodes.entries()) {
    const full = await code.locator('[data-occurrence="' + key + '"]').textContent();
    assert.equal(full, nested && i < 2 ? "(@use(x" + (3 - i) + ") + 32)" : text);
  }
  const line = Buffer.from(artifact.formal.text).subarray(arm.start, call.start).toString().split("\n").length;
  assert.ok((await actions.locator('option[value="' + callIndex + '"]').textContent()).endsWith(" · " + line + " 行"));
  await page.locator("#section-back").click();
  assert.equal(await page.evaluate(() => CSS.highlights.get("section-target").values().next().value.toString()),
    Buffer.from(artifact.formal.text).subarray(call.start, call.end).toString());
  assert.ok(await actions.locator("option").filter({hasText:"回滚 · " + reason}).count() > 0);
  await page.locator("#toggle-gas").click();
  assert.equal(await code.textContent(), excerpt);
  const ordering = defs.find(def =>
    artifact.formal.reading.startsWith("if (x0 != " + weth + ") {", def.body.readingStart));
  assert.ok(ordering && ordering.calls.length === 12);
  const decision = actions.locator("option").filter({hasText:
    "行 · f" + ordering.id + " · 条件选择 · (x0 != " + weth + ")"}).first();
  await actions.selectOption(await decision.getAttribute("value"));
  assert.equal(await scopes.inputValue(), "f" + ordering.id);
  assert.match(await code.textContent(), /^fn f\d+\(x0: uint256\) -> \(uint256, uint256, bool\)/);
  const ordered = await code.textContent();
  assert.ok(ordered.includes("let (x1..x3) = if (x0 < " + weth + ") {"));
  assert.ok(ordered.includes("(0, 0, false)"));
  assert.ok(ordered.includes("(" + weth + ", x0, true)"));
  assert.ok((await code.textContent()).includes("(x0, " + weth + ", false)"));
  await page.locator("#toggle-gas").click();
  const meteredOrder = await code.textContent();
  assert.ok(meteredOrder.includes("@gas(1, 3, 3, 3, 3, 3, 3, 3, 3, 10) if (x0 < " + weth + ") {"));
  assert.ok(meteredOrder.includes("@gas(1, 3, 3, 2, 3, 2, 3, 3, 3, 3, 10) (x1..x3)"));
  assert.ok(meteredOrder.includes("@gas(1, 3, 3) (" + weth + ", x0, true)"));
  assert.ok((await code.textContent()).includes("@gas(3, 3, 3, 8) (x0, " + weth + ", false)"));
  await page.locator("#toggle-gas").click();
  await page.locator("#section-back").click();
  assert.equal(await code.textContent(), excerpt);
  const reading = Buffer.from(artifact.formal.reading);
  const bodyOf = def => reading.subarray(def.body.readingStart, def.body.readingEnd).toString();
  const checked = defs.find(def => bodyOf(def).includes("(0, false)") && bodyOf(def).includes("slice_zero_padded("));
  assert.ok(checked);
  assert.match(await scopes.locator("#section-f" + checked.id).textContent(),
    /检查缓冲区并取值 · 返回 uint256 和成功标志，标志为 false 时调用方回滚/);
  // The word loop reads the image after each preceding write. Inspect
  // the two cursor charges and the path back to this entry separately.
  const copy = defs.find(def => bodyOf(def).startsWith("mut (x4, x5, x6, x11) = (x1, x2, x3, x0);") &&
    bodyOf(def).includes("while (x6 >= 32)"));
  assert.ok(copy && copy.calls.length === 22);
  const copyName = "f" + copy.id;
  const copyLabel = copyName + " · 向前复制整字 · 每次 32 字节，返回起点、长度和更新后的缓冲区";
  assert.ok((await scopes.locator("#section-" + copyName).textContent()).includes(copyLabel));
  const copyAction = actions.locator("option").filter({hasText:copyLabel}).first();
  await actions.selectOption(await copyAction.getAttribute("value"));
  assert.equal(await scopes.inputValue(), copyName);
  const copied = await code.textContent();
  assert.ok(copied.includes("while (x6 >= 32) {"));
  assert.ok(copied.includes("x4 = (32 + x4);\n    x5 = (32 + x5);\n    x6 = (x6 - 32)"));
  assert.doesNotMatch(copied, /(?:continue|break|loop ->)/);
  assert.ok(copied.includes("evm.exp(256, (32 - x6))"));
  assert.equal(copied.split("slice_zero_padded(x11, x4, 32)").length - 1, 2);
  assert.ok(copied.includes("let x19 = ((x3 + x2) - x18);\n  (x18, x19, x17)"));
  await page.locator("#toggle-gas").click();
  const charged = await code.textContent();
  assert.match(charged, /memory\(3, x4, 32, 0\).*slice_zero_padded\(x11, x4, 32\)/);
  assert.match(charged, /memory\(3, x5, 32, 0\).*overlay\(x11, x5,/);
  assert.ok(charged.includes("let x19 = @gas(3, 3, 3) ((x3 + x2) - x18);"));
  await page.locator("#section-back").click();
  const atCopy = copy.calls.find(use => arm.start <= use.start && use.end <= arm.end);
  assert.ok(atCopy);
  assert.equal(await page.evaluate(() => CSS.highlights.get("section-target").values().next().value.toString()),
    Buffer.from(artifact.formal.text).subarray(atCopy.start, atCopy.end).toString());
  await checkCallAcrossGas(page, artifact.formal, atCopy, arm, true);
  await page.locator("#toggle-gas").click();
  assert.equal(await code.textContent(), excerpt);
  const reply = defs.find(def => /^if \(x0 == 0\) /.test(bodyOf(def)) && /slice\(x2, 0, x[08]\)/.test(bodyOf(def)));
  assert.ok(reply && reply.calls.length === 22);
  const replyLabel = "f" + reply.id + " · 保存返回数据 · 空时保留缓冲区，偏移为 96";
  const replyName = "f" + reply.id;
  const inlineReply = excerpt.indexOf(replyName + "(");
  assert.ok(inlineReply > 0);
  await inspectToken(page, code, replyName, inlineReply);
  assert.equal(await page.locator("#term-example").textContent(),
    "x0: uint256 ← evm.returndatasize()\nx1: bytes ← buffer\nx2: bytes ← evm.returndata()");
  await page.keyboard.press("Escape");
  await page.evaluate(() => getSelection().removeAllRanges());
  const replyOption = actions.locator("option").filter({hasText:replyLabel}).first();
  const atReply = reply.calls.find(use => arm.start <= use.start && use.end <= arm.end);
  assert.ok(atReply);
  await actions.selectOption(await replyOption.getAttribute("value"));
  assert.equal(await scopes.inputValue(), "f" + reply.id);
  assert.equal(await actions.locator("option").count(), reply.calls.length + 1);
  const saved = await code.textContent();
  const size = saved.includes("let x8 = x0;") ? "x8" : "x0";
  assert.ok(saved.includes("(x0, 96, x1)"));
  assert.ok(saved.includes("slice(x2, 0, " + size + ")"));
  if (size === "x0") assert.ok(saved.includes("let x7 = overlay(overlay(x1, 64,"));
  await page.locator("#toggle-gas").click();
  const paidReply = await code.textContent();
  assert.ok(paidReply.includes("reply_range(3, x9, 0, " + size + ", 3)"));
  if (size === "x0") {
    assert.ok(paidReply.includes("let x7 = @gas(2) @gas(3, memory(3, x3, 32, 0))"));
    assert.ok(paidReply.includes("@inline x9 = @gas(2) @gas(3, 3, 3, 3) (x3 + 32)"));
  }
  await page.locator("#section-back").click();
  assert.equal(await page.evaluate(() => CSS.highlights.get("section-target").values().next().value.toString()),
    Buffer.from(artifact.formal.text).subarray(atReply.start, atReply.end).toString());
  await checkCallAcrossGas(page, artifact.formal, atReply, arm, true);
  await page.locator("#toggle-gas").click();
  assert.equal(await code.textContent(), excerpt);
  const readWord = defs.find(def => bodyOf(def) === "unpack_bytes<uint256>(slice_zero_padded(x0, x1, 32))");
  assert.ok(readWord);
  assert.match(await scopes.locator("#section-f" + readWord.id).textContent(), /从偏移 x1 读取 32 字节 · 右侧补零/);
  const helper = defs.find(def => def.calls.some(use =>
    arm.start <= use.start && use.end <= arm.end));
  assert.ok(helper);
  const name = "f" + helper.id;
  const option = actions.locator("option").filter({hasText:new RegExp("行 · " + name + " ·")}).first();
  await actions.selectOption(await option.getAttribute("value"));
  assert.equal(await scopes.inputValue(), name);
  assert.ok((await code.textContent()).startsWith("fn " + name + "("));
  assert.equal(await actions.locator("option").count(), helper.calls.length + 1);
  await page.locator("#toggle-gas").click();
  assert.ok((await code.textContent()).includes("@gas("));
  await page.locator("#toggle-gas").click();
  await page.locator("#section-back").click();
  assert.equal(await code.textContent(), excerpt);
  await page.locator("#section-all").click();
  assert.equal(await code.textContent(), artifact.formal.reading);
  assert.ok(artifact.formal.reading.includes("evm.staticcall_into("));
  assert.ok(artifact.formal.reading.includes('if !(x108) { revert hex"" };'));
  // Even the largest projection only contains the existing source mapping.
  await code.press("F2");
  await page.keyboard.press("ArrowRight");
  assert.ok(await page.locator("#term-card").isVisible());
  assert.ok(await code.evaluate(pane => !pane.querySelector("*:not(.occurrence)")));
  await page.keyboard.press("Escape");
  const padding = defs.find(def => bodyOf(def).startsWith("let x3 = (x1 + x2);\n  let x4 = (31 & x1);"));
  assert.ok(padding && padding.calls.length === 9);
  assert.match(await scopes.locator("#section-f" + padding.id).textContent(),
    /按长度补齐最后一个字 · 返回偏移、长度和缓冲区/);
  await inspectToken(page, code, "f" + padding.id, padding.calls[0].readingStart);
  assert.match(await page.locator("#term-example").textContent(),
    /x1: uint256 ← x\d+ · 字节长度\nx2: uint256 ← x\d+ · 起始偏移/);
  assert.match(await page.locator("#term-rule").textContent(), /保留末字中的有效字节.*偏移 64 读取游标/);
  await page.keyboard.press("Escape");
  await code.locator(".role-value").first().click();
  assert.ok(await page.locator("#origin-links button").count() > 0);
  assert.ok(await page.locator("#source-panel").isVisible());
  await page.locator("#toggle-abi").click();
  assert.ok(await page.locator("#source-panel").isHidden());
  const branch = page.locator("#abi-branch");
  const menu = page.locator("#abi-selector");
  assert.equal(await menu.locator("option").count(), 24);
  const measured = artifact.layouts.find(item => item.params.some(p => p.uses?.length));
  assert.ok(measured);
  await menu.selectOption(measured.selector);
  const usageLinks = page.locator("#abi-params .abi-uses button");
  const witnesses = measured.params.flatMap(p => p.uses ?? []);
  assert.equal(await usageLinks.count(), witnesses.length);
  const highlighted = () => code.evaluate(() => CSS.highlights.get("abi-target").values().next().value.toString());
  for (const [i, use] of witnesses.entries()) {
    await usageLinks.nth(i).click();
    assert.equal(await highlighted(), Buffer.from(artifact.formal.reading).subarray(use.readingStart, use.readingEnd).toString());
    await page.locator("#toggle-gas").click();
    assert.equal(await highlighted(), Buffer.from(artifact.formal.text).subarray(use.start, use.end).toString());
    await page.locator("#toggle-gas").click();
  }
  for (const item of artifact.layouts) {
    await menu.selectOption(item.selector);
    const b = item.branch;
    const lines = Buffer.from(artifact.formal.reading).subarray(b.readingStart, b.readingEnd).toString().split("\n");
    assert.ok((await branch.textContent()).includes("分支正文 " + lines.length + " 行"));
    await branch.getByRole("button", {name: /末尾/}).click();
    assert.equal(await code.evaluate(() => CSS.highlights.get("abi-target").values().next().value.toString()), lines.at(-1));
  }
  await page.locator("#abi-jump").click();
  await page.locator("#toggle-abi").click();
  // Scrolling away from the selection should not snap back to either
  // the last inspected source occurrence or the ABI function on expansion.
  const anchor = await code.evaluate(pane => {
    const statements = pane.querySelectorAll(".role-statement");
    const mid = statements[Math.floor(statements.length / 2)];
    pane.scrollTop = mid.offsetTop - 10;
    return mid.dataset.occurrence;
  });
  await page.locator("#toggle-gas").click();
  assert.equal(await code.textContent(), artifact.formal.text);
  // Inline definitions above the anchor can change the line count.
  const visible = await code.locator('[data-occurrence="' + anchor + '"]').evaluate(el => {
    const pane = el.closest("pre").getBoundingClientRect(), rect = el.getClientRects()[0];
    return rect.top >= pane.top - 1 && rect.bottom <= pane.bottom + 1;
  });
  assert.ok(visible);
  assert.ok(await code.evaluate(pane => pane.scrollWidth > pane.clientWidth));
  await code.evaluate(pane => pane.scrollTo(0, 0));
  const point = await termPoint(code, "@code");
  await page.mouse.move(point.x, point.y);
  await page.locator("#term-signature").filter({hasText: /^@code/}).waitFor();
  assert.ok(await code.evaluate(pane => !pane.querySelector("*:not(.occurrence)")));
  assert.deepEqual(errors, []);
});
