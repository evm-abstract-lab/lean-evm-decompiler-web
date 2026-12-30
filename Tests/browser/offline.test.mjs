import assert from "node:assert/strict";
import { execFile } from "node:child_process";
import { access, mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import test from "node:test";
import { fileURLToPath, pathToFileURL } from "node:url";
import { promisify } from "node:util";
import { chromium } from "playwright-core";

const root = fileURLToPath(new URL("../../", import.meta.url));
const core = resolve(process.env.DECOMPILER_CORE || join(root, ".lake/packages/lean_evm_decompiler"));
const cli = join(core, ".lake/build/bin/decompile");
const exporter = join(root, "offline/export_page.py");
const exec = promisify(execFile);
const generate = (source, output, ...args) =>
  exec("python3", [exporter, "--cli", cli, "--file", source, "--out", output, ...args]);

// Tests here cover the external CLI, the two JSON decoders, the DOM and
// download bytes. The executable language itself has a separate Lean proof.
test("the reader checks external bytes, rejects modified packets and keeps existing files", async t => {
  const temp = await mkdtemp(join(tmpdir(), "lean-reader-"));
  t.after(() => rm(temp, {force: true, recursive: true}));
  const source = join(temp, "runtime.hex"), output = join(temp, "read.html");
  const packet = join(temp, "provided.json");
  const runtime = "60015f5260205ff3";
  const {stdout} = await exec(cli, ["--artifact", runtime]);
  const ok = JSON.parse(stdout);
  await writeFile(packet, stdout);
  await writeFile(source, "0x6001 5F5260205FF3\n");
  await generate(source, output, "--packet", packet);
  const original = await readFile(output);
  const exact = join(temp, "exact.html");
  await generate(source, exact, "--packet", packet, "--exact");
  assert.deepEqual(await readFile(exact), original);
  await assert.rejects(generate(source, output), /already exists/);
  assert.deepEqual(await readFile(output), original);
  const reject = async (pattern, ...args) => {
    const dest = join(temp, "rejected.html");
    await assert.rejects(generate(source, dest, ...args), pattern);
    await assert.rejects(access(dest), {code:"ENOENT"});
  };
  await writeFile(packet, stdout.trimEnd());
  await reject(/verification/, "--packet", packet, "--exact");
  await writeFile(packet, '{"source":"0x",' + stdout.trimStart().slice(1));
  await reject(/duplicate field|verification/, "--packet", packet);
  ok.formal.reading += "\n";
  await writeFile(packet, JSON.stringify(ok));
  await reject(/verification/, "--packet", packet);
  await writeFile(packet, stdout);
  await writeFile(source, "00");
  await reject(/verification/, "--packet", packet);
  await writeFile(source, "f1");
  await reject(/HIR only at PC/);
  await reject(/HIR only at PC/, "--exact");
  for (const malformed of ["AB5", "0 x00", "f\f1", "0x0x10"]) {
    await writeFile(source, malformed);
    await reject(/hexadecimal runtime/);
    await assert.rejects(exec(cli, ["--artifact","--file",source]));
  }
  await writeFile(source, runtime);
  const unrestricted = join(temp, "unrestricted.html");
  await generate(source, unrestricted, "--reading-context", "unrestricted", "--exact");
  assert.ok((await readFile(unrestricted, "utf8")).includes('"profile":"unrestricted"'));
});

test("offline help distinguishes negation from comparisons in both projections", async t => {
  const temp = await mkdtemp(join(tmpdir(), "lean-guards-"));
  t.after(() => rm(temp, {force: true, recursive: true}));
  const browser = await chromium.launch({executablePath:process.env.CHROMIUM_PATH, headless:true});
  t.after(() => browser.close());
  const page = await browser.newPage();
  page.setDefaultTimeout(10000);
  const errors = [];
  page.on("pageerror", err => errors.push(String(err)));
  for (const [hex, operators] of [
    ["365b341561000e575f805e5f5ffd5b602081101561001e575f805e5f5ffd5b5f5500", ["!", "==", "&&", ">="]],
    ["365b341515610017575b602081101561001b575b5f55005b5f50fe5b5f50fe", ["!=", "||", ">="]],
  ]) {
    const source = join(temp, hex + ".hex"), output = join(temp, hex + ".html");
    await writeFile(source, hex);
    await generate(source, output);
    await page.goto(pathToFileURL(output).href);
    for (const mode of ["reading", "text"]) {
      if (mode === "text") await page.locator("#text").click();
      const code = page.locator("#code");
      await code.locator(".kw").filter({hasText: /^if$/}).click();
      assert.equal(await page.locator("#definition code").textContent(), "if cond { a } else { b }");
      for (const word of operators) {
        await code.locator(".op").and(page.getByText(word, {exact:true})).click();
        const signature = word === "!" ? "!(b)" : "(a " + word + " b)";
        assert.equal(await page.locator("#definition code").textContent(), signature + " → bool");
      }
    }
  }
  assert.deepEqual(errors, []);
});

test("a single file retains the paired instruction links, local scope, and the full document", async t => {
  const temp = await mkdtemp(join(tmpdir(), "lean-reader-"));
  t.after(() => rm(temp, {force: true, recursive: true}));
  const source = join(temp, "图 <script> ' &.hex");
  const output = join(temp, "read.html");
  const sourceBytes = await readFile(join(core, "Tests/Fixtures/weth9.hex"));
  await writeFile(source, sourceBytes);
  await generate(source, output);
  const {stdout: formal} = await exec(cli, ["--formal", "--file", source], {encoding:"buffer"});
  const browser = await chromium.launch({executablePath:process.env.CHROMIUM_PATH, headless:true});
  t.after(() => browser.close());
  const page = await browser.newPage({viewport:{width:1350,height:895}, acceptDownloads:true});
  const errors = [], external = [];
  page.on("pageerror", err => errors.push(String(err)));
  await page.route("**/*", route => {
    if (route.request().url().startsWith("file:")) return route.continue();
    external.push(route.request().url());
    return route.abort();
  });
  page.setDefaultTimeout(10000);
  await page.goto(pathToFileURL(output).href);
  const code = page.locator("#code");
  await code.locator(".line").first().waitFor();
  assert.equal(await page.locator("h1").textContent(), "图 <script> ' &");
  assert.equal(await page.locator("h1 script").count(), 0);
  assert.ok(await code.locator(".line").count() <= 120);
  const readPage = () => code.locator(".line").allTextContents();
  const firstPage = await readPage();
  const mapping = code.locator(".line").filter({hasText:"slot.mapping"}).first();
  assert.match(await mapping.getAttribute("data-note"), /根槽 3 和键 x2/);
  await page.locator("#annotations").uncheck();
  assert.equal(await code.locator("[data-note]").count(), 0);
  assert.deepEqual(await readPage(), firstPage);
  await page.locator("#annotations").check();
  assert.deepEqual(await readPage(), firstPage);
  await code.getByText("slot.mapping", {exact:true}).first().click();
  assert.match(await page.locator("#definition").textContent(), /槽号/);
  await page.locator("#more summary").click();
  assert.match(await page.locator("#formula").textContent(), /EvmLang\/.*\.lean/);
  await code.locator(".line.marked .local").filter({hasText:/^x2$/}).click();
  assert.match(await code.locator(".line.marked").textContent(), /let x2 = evm\.caller/);
  assert.equal(await code.locator(".local.linked").count(), 3);
  await page.locator("#note button").click();
  assert.match(await code.locator(".marked").textContent(), /slot\.mapping/);
  const writes = page.locator("#index button").filter({hasText:"存储写入"});
  await writes.click();
  assert.match(await code.locator(".marked").textContent(), /evm\.sstore/);
  const first = await code.locator(".marked").getAttribute("data-num");
  await writes.click();
  assert.notEqual(await code.locator(".marked").getAttribute("data-num"), first);
  await writes.click({modifiers:["Shift"]});
  assert.equal(await code.locator(".marked").getAttribute("data-num"), first);
  await code.locator(".marked").click({position:{x:18,y:10}});
  await page.locator("#instr button").filter({hasText:"1164 SSTORE"}).click();
  assert.equal(await page.locator("#at").inputValue(), "1164");
  await page.locator("#text").click();
  assert.match(await code.locator(".marked").textContent(), /evm\.sstore/);
  assert.ok(await page.locator("#annotations").isDisabled());
  assert.equal(await code.locator("[data-note]").count(), 0);
  const downloaded = page.waitForEvent("download");
  await page.locator("#download").click();
  assert.deepEqual(await readFile(await (await downloaded).path()), formal);
  await page.setViewportSize({width:390,height:790});
  assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
  assert.deepEqual(external, []);
  assert.deepEqual(errors, []);
});

test("optional function positions distinguish identical calls and ignore lookalikes", async () => {
  // A projection unit check, outside the external CLI's replay boundary.
  await exec("python3", ["-B", "-c", String.raw`
from offline.export_page import function_sites
header = b"fn f0(x0: uint256) -> uint256 {\n  "
body = b"x0"
prefix = 'ascii"🔎 f0(x1)" '.encode()
raw = header + body + b"\n}\n\n" + prefix + b"f0(x1) f0(x1)\n"
lines = [i for i, c in enumerate(raw) if c == 10]
start = raw.index(b'f0(x1)', raw.index(b'" '))
site = lambda pos: dict(start=pos, end=pos + 6)
fn = dict(id=0, body=dict(start=len(header), end=len(header)+len(body)),
          calls=[site(start), site(start + 7)])
index = lambda defs: function_sites(defs, raw, lines, "start", "end")
col = len(prefix.decode()) + 1  # one surrogate pair
assert index([fn]) == [(0, [(4, col, -1), (4, col+7, -1)])]
assert not index(None) and not index([]) and not index([{}])
for wrong in [dict(id=1), dict(calls=[site(raw.index(b"f0(x1)"))]),
              dict(calls=[site(start)] * 2), dict(calls=[dict(start=start, end=start+5)]),
              dict(calls=[dict(start=start, end=start+13)])]:
    assert not index([fn | wrong])
`], {cwd:root});
});

test("offline helper visits return to the exact paired call and restore a branch", async t => {
  const temp = await mkdtemp(join(tmpdir(), "lean-reader-"));
  t.after(() => rm(temp, {force:true, recursive:true}));
  const source = join(core, "Tests/Fixtures/router02.hex");
  const packet = join(temp, "packet.json"), output = join(temp, "read.html");
  const {stdout} = await exec(cli, ["--artifact", "--file", source], {maxBuffer:64 << 20, encoding:"buffer"});
  await writeFile(packet, stdout);
  await generate(source, output, "--packet", packet, "--exact");
  const {formal, layouts} = JSON.parse(stdout);
  const defs = formal.certificate.functions;
  const inside = (p, body) => body && body.start <= p.start && p.end <= body.end;
  // Exercise a nested pair whenever the core emits one. Older cores
  // publish only main-body calls for the same fixture.
  const nested = defs.flatMap(fn => fn.calls.map(use => ({fn, use,
    outer:defs.find(d => inside(use, d.body))
  }))).find(site => site.outer);
  const branch = p => layouts.findIndex(a => inside(p, a.branch));
  const outer = nested?.outer || defs.find(d => d.calls.slice(1).some(p => branch(p) >= 0));
  const call = outer.calls.slice(1).find(p => branch(p) >= 0);
  assert.ok(call, "a noninitial use in an entry branch");
  const location = (key, p) => {
    const at = key === "text" ? p.start : p.readingStart;
    const rows = Buffer.from(formal[key]).subarray(0, at).toString().split("\n");
    return [rows.length, rows.at(-1).length];
  };
  const browser = await chromium.launch({executablePath:process.env.CHROMIUM_PATH, headless:true});
  t.after(() => browser.close());
  const page = await browser.newPage({viewport:{width:320,height:740}});
  const errors = [];
  page.on("pageerror", err => errors.push(String(err)));
  await page.route("**/*", route => {
    if (route.request().url().startsWith("file:")) return route.continue();
    errors.push(route.request().url());
    return route.abort();
  });
  page.setDefaultTimeout(10000);
  await page.goto(pathToFileURL(output).href);
  const code = page.locator("#code"), scope = page.locator("#scope"), back = page.locator("#back-call");
  const box = async () => {
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
    assert.ok(await code.locator(".line").count() <= 120);
  };
  const declaration = async (key, fn) => {
    const marked = code.locator(".marked");
    assert.equal(Number(await marked.getAttribute("data-num")), location(key, fn.body)[0] - 1);
    assert.ok((await marked.textContent()).startsWith("fn f" + fn.id + "("));
    assert.equal(await marked.locator(".call").count(), 0);
    await box();
  };
  const occurrence = async (key, fn, use, returned = false) => {
    const [line, col] = location(key, use);
    const row = code.locator('.line[data-num="' + line + '"]');
    assert.equal(await row.textContent(), formal[key].split("\n")[line - 1]);
    const button = row.locator(returned ? ".call[aria-current]" : ".call");
    assert.equal(await button.textContent(), "f" + fn.id);
    assert.equal(await button.evaluate(el => {
      const r = document.createRange();
      r.setStart(el.closest(".line"), 0); r.setEndBefore(el);
      return r.toString().length;
    }), col);
    if (returned) assert.equal(await code.locator(".marked").getAttribute("data-num"), String(line));
    return button;
  };
  await page.selectOption("#selector", String(branch(call)));
  await scope.click();
  await page.selectOption("#kind", "line");
  await page.fill("#at", String(location("reading", call)[0]));
  await page.click("#go");
  assert.equal(await scope.getAttribute("aria-pressed"), "true");
  await (await occurrence("reading", outer, call)).click();
  assert.equal(await scope.getAttribute("aria-pressed"), "false");
  await declaration("reading", outer);
  await page.click("#text");
  await declaration("text", outer);
  if (nested) {
    const {fn, use} = nested;
    const child = await occurrence("text", fn, use);
    const line = location("text", use)[0];
    await code.locator('.line[data-num="' + line + '"] .call ~ .local').first().click();
    assert.match(await page.locator("#note").textContent(), /纯函数的参数/);
    await page.locator("#note button").click();
    await child.press("Enter");
    await declaration("text", fn);
    assert.equal(await page.locator("#call-chain").textContent(), "f" + outer.id + " → f" + fn.id);
    await page.click("#reading");
    await declaration("reading", fn);
    await page.keyboard.press("Escape");
    const returned = await occurrence("reading", fn, use, true);
    assert.ok(await returned.evaluate(el => el === document.activeElement));
    await page.click("#text");
    await occurrence("text", fn, use, true);
  }
  await page.uncheck("#wrap");
  await back.click();
  const original = await occurrence("text", outer, call, true);
  assert.ok(await original.evaluate(el => el === document.activeElement));
  assert.equal(await scope.getAttribute("aria-pressed"), "true");
  assert.ok(await back.isHidden());
  await page.click("#reading");
  await occurrence("reading", outer, call, true);
  await box();
  // A saved link may go straight to a unique branch. Downloads keep
  // the complete original document even in a clipped view.
  const selector = "0x38ed1739";
  const index = layouts.findIndex(x => x.selector === selector);
  assert.ok(index >= 0 && layouts[index].branch);
  const url = pathToFileURL(output);
  url.hash = selector;
  await page.goto("about:blank");
  await page.goto(url.href);
  assert.equal(await page.inputValue("#selector"), String(index));
  assert.equal(await scope.getAttribute("aria-pressed"), "true");
  const originalLine = location("reading", layouts[index].branch)[0];
  assert.equal(await code.locator(".line").first().getAttribute("data-num"), String(originalLine));
  await page.click("#text");
  assert.equal(await scope.getAttribute("aria-pressed"), "true");
  const first = location("text", layouts[index].branch)[0];
  assert.equal(await code.locator(".line").first().getAttribute("data-num"), String(first));
  await page.evaluate(() => { location.hash = "0x38ed1739extra"; });
  await page.waitForFunction(() => document.querySelector("#selector").value === "-1");
  assert.ok(await scope.isHidden());
  assert.equal(await code.locator(".line").first().getAttribute("data-num"), "1");
  await box();
  assert.deepEqual(errors, []);
});
