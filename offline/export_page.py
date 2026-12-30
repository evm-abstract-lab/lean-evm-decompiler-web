#!/usr/bin/env python3
"""Build a portable, paginated page for an externally verified formal document."""

import argparse
from bisect import bisect_left
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
WEB = HERE.parent / "web"


def check(test, message):
    if not test:
        raise ValueError(message)


def unique_pairs(pairs):
    # Lean and Python must see a single value for every field, including
    # nested ones. An externally supplied file may use duplicate keys.
    out = {}
    for key, value in pairs:
        check(key not in out, "duplicate field in the supplied artifact")
        out[key] = value
    return out


def shell(language):
    vocabulary = (WEB / "lang-semantics.js").read_text(encoding="utf-8")
    helpers = (WEB / "lang-help.js").read_text(encoding="utf-8")
    header = 'import {describeTerm, languageVersion} from "./lang-semantics.js";'
    check(helpers.startswith(header), "language help imports changed")
    check(
        f'export const languageVersion = "{language}";' in vocabulary,
        "the language revision of this artifact does not match the reader",
    )
    # Inline both modules into a private closure for file:// use. No
    # loader, network request, script evaluation or local server required.
    script = vocabulary + "\n" + helpers.removeprefix(header)
    check("</script" not in script.lower(), "invalid language help source")
    script = re.sub(r"^export ", "", script, flags=re.MULTILINE)
    html = (HERE / "single.html").read_text(encoding="utf-8")
    check(html.count("/*HELP*/") == html.count("/*EXAMPLES*/") == 1, "template changed")
    return html.replace("/*HELP*/", script)


def candidates(path, selectors):
    if not path:
        return {}
    from collections import defaultdict

    try:
        from Crypto.Hash import keccak
    except ImportError:
        try:
            from Cryptodome.Hash import keccak
        except ImportError as error:
            raise ValueError("the optional signature catalog requires PyCryptodome") from error
    result = defaultdict(list)
    wanted = {s.encode() for s in selectors}
    if not wanted:
        return result
    with path.open("rb") as signatures:
        for row in signatures:
            if row[:10] not in wanted or row[10:11] != b"\t":
                continue
            sig = row[11:].strip()
            if len(sig) > 512 or not re.fullmatch(
                rb"[A-Za-z_$][A-Za-z0-9_$]*\([a-zA-Z0-9_(),\[\]]*\)", sig
            ):
                continue
            hashed = "0x" + keccak.new(digest_bits=256, data=sig).hexdigest()[:8]
            if hashed.encode() == row[:10] and sig.decode() not in result[hashed]:
                result[hashed].append(sig.decode())
    return result


def function_sites(defs, raw, lines, first, past):
    """Translate optional replayed byte ranges to line numbers and JS columns."""
    def span(site):
        lo, hi = site[first], site[past]
        check(type(lo) is int and type(hi) is int and 0 <= lo < hi <= len(raw), "invalid range")
        return lo, hi

    def line_start(row):
        return lines[row - 1] + 1 if row else 0

    def invocation(call, head):
        # The first argument can contain a nested @gas expression.
        if not call.startswith(head) or b"\n" in call or call.count(b'"') % 2:
            return False
        depth = 0
        for token in re.finditer(rb'"[^"]*"|[()]', call):
            if token[0] == b"(":
                depth += 1
            elif token[0] == b")":
                depth -= 1
                if not depth:
                    return token.end() == len(call)
        return False

    if not isinstance(defs, list) or not defs:
        return []
    # The certificate records function bodies. The declaration occupies
    # exactly the preceding line. Never search for names in the document.
    index, ends = [], []
    try:
        for i, fn in enumerate(defs):
            lo, hi = span(fn["body"])
            row = bisect_left(lines, lo) - 1
            if type(fn["id"]) is not int or fn["id"] != i or row < 0:
                return []
            start = line_start(row)
            if (ends and start != ends[-1] + 4) or not raw.startswith(f"fn f{i}(".encode(), start):
                return []
            if raw[lo - 5:lo] != b" {\n  " or raw[hi:hi + 4] != b"\n}\n\n":
                return []
            index.append((row, []))
            ends.append(hi)

        for i, fn in enumerate(defs):
            head = f"f{i}(".encode()
            previous = ends[i] + 4
            if not isinstance(fn["calls"], list):
                return []
            for use in fn["calls"]:
                lo, hi = span(use)
                row = bisect_left(lines, lo)
                prefix = raw[line_start(row):lo]
                if lo < previous or not invocation(raw[lo:hi], head):
                    return []
                if prefix.count(b'"') % 2 or re.search(rb"[\w.]$", prefix):
                    return []
                # A physical site in another helper belongs to its body,
                # even when several outer calls share that same site.
                owner = bisect_left(ends, hi)
                if owner == len(defs):
                    if lo < ends[-1] + 4:
                        return []
                    owner = -1
                elif lo < defs[owner]["body"][first]:
                    return []
                col = len(prefix.decode().encode("utf-16-le")) // 2
                index[i][1].append((row, col, owner))
                previous = hi
    except (KeyError, TypeError, ValueError):
        return []
    return index


def projection(packet, view):
    text = packet["formal"][view]
    raw = text.encode()
    lines = [p.start() for p in re.finditer(b"\n", raw)]
    first, past = ("start", "end") if view == "text" else ("readingStart", "readingEnd")

    def line(at):
        check(type(at) is int and 0 <= at <= len(raw), "invalid byte offset")
        return bisect_left(lines, at)

    def locate(spot):
        return line(spot[first])

    arms = []
    for item in packet["layouts"]:
        entry = dict(condition=locate(item))
        arm = item.get("branch")
        if arm:
            entry.update(
                first=locate(arm), last=line(arm[past] - 1), shared=bool(arm.get("shared"))
            )
        words = []
        for p in item["params"]:
            label = "arg" + str(p["word"])
            hint = p["candidate"]
            if "conditional" in p["evidence"]:
                hint += " · 分支内读取"
            if "validated" not in p["evidence"] and (
                "boolean" in p["evidence"] or p.get("bits") is not None
            ):
                hint += " · 仅观察到用法"
            if "validated" in p["evidence"]:
                hint += " · 有编码检查"
            words.append([label + " · " + hint, locate(p)])
            if "lengthRead" in p:
                words.append([label + " · 长度", locate(p["lengthRead"])])
            for f in p["fields"]:
                if first not in f:
                    continue
                offset = f["offset"]
                if p["kind"] == "array":
                    index, field = divmod(offset - 32, p["stride"])
                    part = f"[{index}] +{field}"
                elif p["kind"] == "bytes":
                    part = f" 内容 +{offset - 32}"
                else:
                    part = f" 字段 +{offset}"
                words.append([label + part + " · " + f["candidate"], locate(f)])
            for f in p.get("elementFields", []):
                if first in f:
                    words.append([f"{label}[i] +{f['offset']} · {f['candidate']}", locate(f)])
        entry["words"] = words
        arms.append(entry)
    defs = packet["formal"]["certificate"].get("functions")
    return dict(content=text, arms=arms), locate, function_sites(defs, raw, lines, first, past)


def build_page(packet, target, title, catalog=None):
    """Called after replay-case.py or main has checked the packet and original input."""
    f = packet["formal"]
    check(f["status"] == "certified", "no complete formal program")
    reading, rline, rsites = projection(packet, "reading")
    text, tline, tsites = projection(packet, "text")

    # Both views use the same function id and occurrence ordinal.
    def owners(sites):
        return [[owner for _, _, owner in calls] for _, calls in sites]

    if rsites and owners(rsites) == owners(tsites):
        reading["functions"], text["functions"] = rsites, tsites
    rows = f["certificate"]["rows"]
    selectors = [arm["selector"] for arm in packet["layouts"]]
    # Preserve the paired positions of each actual mapping. A repeated
    # PC can have many occurrences. Identical line pairs need one stop.
    points = {}
    for m in packet["mapping"]:
        pc = rows[m["step"]]["pc"]
        points.setdefault(pc, {})[(rline(m), tline(m))] = None
    pc_lines = {k: list(v) for k, v in sorted(points.items())}
    instructions = {i["pc"]: i["name"] for i in packet["disassembly"] if i["pc"] in points}
    info = dict(
        title=title,
        source=packet["source"][2:],
        hash=packet["sourceKeccak256"],
        profile=f["text"].splitlines()[0].split()[-1],
        rows=len(rows),
        selectors=selectors,
        names=candidates(catalog, selectors),
        pc=pc_lines,
        ops=instructions,
        text=text,
        reading=reading,
    )
    html = shell(packet["versions"]["language"])
    # No runtime bytes, title or dictionary entry enter executable script
    # or HTML markup. The viewer uses text nodes for the loaded data.
    data = json.dumps(info, ensure_ascii=False, separators=(",", ":")).replace("<", "\\u003c")
    with target.open("x", encoding="utf-8") as stream:
        stream.write(html.replace("/*EXAMPLES*/", data))


def generate(args):
    if args.out.exists():
        raise ValueError("select a new output path, the given file already exists")
    cli = args.cli.resolve(strict=True)
    # Match RuntimeInput.reference. Recognize the prefix before removing
    # internal spaces. Python's split() accepts extra whitespace characters.
    raw = args.file.read_bytes()
    clean = raw.decode("ascii").strip(" \t\r\n").lower().removeprefix("0x")
    runtime = re.sub(r"[ \t\r\n]", "", clean)
    check(
        re.fullmatch(r"(?:[0-9a-f]{2})*", runtime),
        "expected a text file with hexadecimal runtime bytes",
    )
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    profile = args.reading_context or "evm64"
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "artifact.json"
        if args.packet:
            # Verify an immutable copy. The file shown is exactly the one
            # that the CLI consumed, even when another process edits the input.
            path.write_bytes(args.packet.read_bytes())
        else:
            cmd = [cli, "--artifact", "--reading-context", profile, "--stdin"]
            with path.open("xb") as out:
                subprocess.run(cmd, input=raw, stdout=out, check=True)
        command = [cli, "verify", path, "--source", runtime]
        if args.exact:
            command = [cli, "verify-exact", path, "--source", runtime, "--reading-context", profile]
        checked = subprocess.run(command, capture_output=True)
        check(checked.returncode == 0, "verification against the supplied bytecode failed")
        packet = json.loads(
            path.read_bytes(), object_pairs_hook=unique_pairs if args.packet else None
        )
        check(packet["source"] == "0x" + runtime, "identity check failed")
        if not args.packet or args.reading_context or args.exact:
            check(packet["versions"]["profile"] == profile, "entry profile mismatch")
        f = packet["formal"]
        if args.exact:
            # Only the freshly reproduced byte file is accepted here,
            # including the final LF. No second Lean JSON tree is needed.
            expected = f"verified: exact artifact ({profile}, {f['status']})\n"
            check(checked.stdout == expected.encode(), "unexpected canonical replay status")
        else:
            report = json.loads(checked.stdout)
            check(
                report["ok"]
                and report["identity"]
                and report["hir"]
                and report["behavior"] == f["status"],
                "incomplete replay",
            )
            if f["status"] == "certified":
                check(
                    report["mapping"] == report["layouts"] == "replayed"
                    and report["wholeTextParsed"],
                    "complete replay required",
                )
        if f["status"] != "certified":
            raise ValueError(
                f"HIR only at PC {f.get('pc')}: {f.get('reason')}. No HTML was written."
            )
        build_page(packet, args.out, args.file.stem, args.catalog)
        print(
            args.out, packet["sourceKeccak256"], "checked", len(f["text"].encode()), "formal bytes"
        )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--file", required=True, type=Path, help="original hex runtime, with or without 0x"
    )
    p.add_argument("--cli", type=Path, default=Path(".lake/build/bin/decompile"))
    p.add_argument("--out", required=True, type=Path, help="a new HTML file")
    p.add_argument(
        "--catalog", type=Path, help="optional local signature file, requires PyCryptodome"
    )
    p.add_argument("--packet", type=Path, help="replay an existing JSON artifact")
    p.add_argument(
        "--exact", action="store_true", help="compare exact --artifact bytes, including LF"
    )
    p.add_argument(
        "--reading-context",
        choices=("evm64", "unrestricted"),
        help="use this profile for generation or require it for an existing packet",
    )
    args = p.parse_args()
    try:
        generate(args)
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as e:
        p.exit(1, str(e) + "\n")


if __name__ == "__main__":
    main()
