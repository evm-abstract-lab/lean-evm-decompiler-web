import test from "node:test";
import assert from "node:assert/strict";
import { execFile, spawn } from "node:child_process";
import { once } from "node:events";
import { readFile } from "node:fs/promises";
import { createServer } from "node:http";
import { createInterface } from "node:readline";
import { fileURLToPath } from "node:url";
import { chromium } from "playwright-core";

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

test("query a pinned address, fold highlighted code and recover from an empty address", {timeout: 60000}, async (t) => {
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
  const page = await browser.newPage({viewport: {width: 390, height: 844}});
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

test("inspect the complete contextual Router listing and its original analysis duration", {timeout: 180000}, async (t) => {
  const code = (await readFile(core + "Tests/Fixtures/router02.hex", "utf8")).trim();
  const port = await startWorkbench(t, (account) => account === router ? "0x" + code : "0x");
  const origin = "http://127.0.0.1:" + port;
  const query = "?address=" + router + "&context=unrestricted&detail=contextual";
  const reply = await fetch(origin + "/api/decompile" + query);
  assert.equal(reply.status, 200);
  const cold = await reply.json();
  assert.equal(cold.cacheHit, false);
  assert.ok(cold.analysisMs > 0);
  assert.equal(cold.listing.memoryDetail, "contextual");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await browser.newPage({viewport: {width: 390, height: 844}});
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
    {timeout: 45000}, async t => {
  const source = "0x60015f5260205ff3";
  const port = await startWorkbench(t, account => account === weth ? source : "0x");
  const origin = "http://127.0.0.1:" + port;
  const api = origin + "/api/artifact";
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await browser.newPage({viewport: {width: 1180, height: 800}});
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
    artifact.formal.certificate.rows.map(row => String(row.gas)));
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
  assert.equal(await page.locator(".role-resource.linked").textContent(),
    String(artifact.formal.certificate.rows.find(r => r.pc === 3).gas));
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
    {timeout: 45000}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const api = origin + "/api/artifact";
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await browser.newPage({viewport: {width: 390, height: 844}});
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
    {timeout: 20000}, async t => {
  let reads = 0;
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => { reads++; return "0x"; });
  // The code is longer than the HTTP parser's URI limit when hex encoded.
  const longSource = "0x" + "00".repeat(4097);
  const response = await fetch(origin + "/api/artifact", {method: "POST", body: longSource});
  assert.equal(response.status, 200);
  assert.equal((await response.json()).artifact.source, longSource);
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await browser.newPage();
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

test("WETH fills the reader and keeps its mapped selection across fullscreen changes",
    {timeout: 45000}, async t => {
  const source = "0x" + (await readFile(core + fixture, "utf8")).trim();
  const port = await startWorkbench(t, account => account === weth ? source : "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await browser.newPage({viewport: {width: 1440, height: 900}});
  await page.goto("http://127.0.0.1:" + port + "/decompiler?address=" + weth);
  await page.locator("#inspect-address").click();
  const code = page.locator("#formal-code");
  const toggle = page.locator("#toggle-fullscreen");
  await code.waitFor();
  const reading = await code.textContent();
  const word = code.locator(".role-value").filter({hasText: "evm.sload("}).last();
  for (const [width, height] of [[1440, 900], [390, 844]]) {
    await page.setViewportSize({width, height});
    const panel = await code.boundingBox();
    assert.ok(panel.width >= width * (width === 390 ? 0.9 : 0.55));
    assert.ok(panel.height >= height * 0.6);
    await word.click();
    const before = await code.evaluate(pane => pane.scrollTop);
    assert.ok(before > 0);
    const sourceRows = await page.locator("#physical-rows .linked").count();
    assert.ok(sourceRows > 0);
    await toggle.click();
    const full = await code.boundingBox();
    assert.ok(full.width >= width * 0.98 && full.height >= height * 0.9);
    assert.equal(await code.textContent(), reading);
    assert.ok(await word.evaluate(e => e.classList.contains("linked")));
    if (width === 390) await toggle.click();
    else await page.keyboard.press("Escape");
    assert.ok(await page.locator("#formal-fullscreen").isHidden());
    assert.ok(await toggle.evaluate(e => document.activeElement === e));
    assert.ok(Math.abs(await code.evaluate(pane => pane.scrollTop) - before) < 50);
    assert.equal(await page.locator("#physical-rows .linked").count(), sourceRows);
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
  }
  await toggle.click();
  await page.locator("#toggle-gas").click();
  assert.match(await code.textContent(), /^evm-lang osaka message/);
  await page.keyboard.press("Escape");
  assert.ok(await word.evaluate(e => e.classList.contains("linked")));
});

test("SSA language exports show conditional message calls and dynamic fees", {timeout: 45000}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await browser.newPage();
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
    ["0x345f525f515f5260205ff3", "unpack_bytes<uint256>"],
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
    assert.ok(artifact.formal.text.startsWith('evm-lang osaka message\n@code(hex"' + source.slice(2) + '")'));
    if (operation === "evm.exp") assert.match(artifact.formal.text, /exponent\(/);
    if (operation === "evm.delegatecall_into") {
      assert.match(artifact.formal.reading, /slice\(evm\.returndata\(\),/);
      assert.match(artifact.formal.text, /reply_range\(/);
    }
    if (operation === "pack_bytes") {
      assert.match(artifact.formal.text, /memory\(3, 128, 32, 0\)/);
      assert.ok(!artifact.formal.reading.includes("evm.mstore"));
    }
  }
  assert.deepEqual(errors, []);
});

test("Router02 loads both complete projections and links its source with no RPC",
    {timeout: 60000}, async t => {
  const origin = "http://127.0.0.1:" + await startWorkbench(t, () => "0x");
  const browser = await chromium.launch({executablePath: process.env.CHROMIUM_PATH || undefined});
  t.after(() => browser.close());
  const page = await browser.newPage();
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
  await page.waitForFunction(() => document.querySelector("#formal-code").textContent.includes("evm.staticcall_into("));
  // The JSON is larger than Chromium's inspector response cache. Check
  // the actual download that the reader exposes to its users.
  const download = page.waitForEvent("download");
  await page.locator("#download-json").click();
  const artifact = JSON.parse(await readFile(await (await download).path(), "utf8"));
  assert.equal(artifact.formal.status, "certified");
  assert.equal(artifact.source, source);
  assert.equal(new Set(artifact.mapping.map(row => row.step)).size, artifact.formal.certificate.rows.length);
  assert.match(await page.locator("#artifact-time").textContent(), /[1-9][\d,]* 毫秒/);
  assert.equal(await code.textContent(), artifact.formal.reading);
  assert.ok(artifact.formal.reading.includes("unless "));
  await code.locator(".role-value").first().click();
  assert.ok(await page.locator("#origin-links button").count() > 0);
  await page.locator("#toggle-gas").click();
  assert.equal(await code.textContent(), artifact.formal.text);
  assert.deepEqual(errors, []);
});
