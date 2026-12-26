#!/usr/bin/env python3
"""How far the unchanged code of other compilers comes on its way to a proof.

    compiled_score.py [PATTERN ...] [--jobs N] [--seconds S] [--drafts] [--spoil] [-o FILE] [--against FILE]

For each build in tests/compiled: lift the bytes, join them with the specification of their contract
(tests/compiled/specs/<folder of the source>/<contract>.hence, with a <contract>.link.json if names differ), and let `core.py verify` check the package. PATTERN picks builds
by a part of their name, such as Counter/ or vyper-0.4.3 or Token/solc-0.8.36-ir-200.

    verified        the certificate holds for these bytes
    open            some conditions are not proved; `why` counts them by method and reason
    refused         the package does not fit the bytes, or the specification says something else
    time            no answer after S seconds
    not linked      the lifter does not find a table, a loop or a method that the specification has
    not lifted      the lifter stops
    no specification
    draft with gaps with --drafts: the lifter has no words for some of what the code does
    not changed     with --spoil: the script found no byte to change

With --drafts nobody has written the specification: it is what `backend.lift draft` prints for the same bytes, without an edit.

With --spoil the first byte of an event or of a selector is changed, in the runtime and in the creation code. No such build
may be verified. --against compares with an earlier file and fails if a build is no longer verified."""
import argparse
import collections
import concurrent.futures
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend.core.evm import topic
FOLDER = ROOT / "tests/compiled"
# Sources whose contracts answer as those of another folder do, unless they have a specification of their own.
ALIKE = {"solidity-0.4": "solidity-0.5", "vyper-0.3": "vyper-0.4", "vyper-0.2": "vyper-0.4"}
# Builds with a fault of their compiler. Their specification is that of the source, so they must not verify.
WRONG = {"Purse/vyper-0.3.7-legacy-none", "Purse/vyper-0.3.7-legacy-gas"}
# How old compilers read calldata and answers that are too short or have dirty bits. It is the same source otherwise, so the line is added here.
DECODES = {"solc-0.4": "short wide", "solc-0.5": "wide", "solc-0.6": "wide", "solc-0.7": "wide", "vyper-0.2": "short wide answers",
           "vyper-0.3": "short constructor", "vyper-0.4": "short constructor"}
ORDER = ("verified", "open", "refused", "time", "not linked", "not lifted", "no specification", "draft with gaps", "not changed")


def specification(build):
    folder, name = build["sources"]["0"].rsplit("/", 1)
    name = name.rsplit(".", 1)[0]
    places = [FOLDER / "specs" / f / f"{name}.hence" for f in (folder, ALIKE.get(folder)) if f]
    return next((p for p in places if p.exists()), None)


def decoded(text, build):
    """The specification with the line `decodes ...` of the compiler, unless it has one."""
    word = next((w for version, w in DECODES.items() if build.startswith(version+".")), None)
    if not word or re.search(r"^\s*decodes\b", text, re.M):
        return text
    out, n = re.subn(r"^contract \w+ \{\n", lambda m: f"{m[0]}  decodes {word}\n", text, count=1, flags=re.M)
    if not n:
        raise RuntimeError(f"{build}: no contract in the specification")
    return out


def spoiled(runtime, creation, build):
    """Both codes with one changed byte that matters: in the topic of an event if the code has one, else in a selector. Other
    numbers will not do. A mask of a length, for example, has bytes that change nothing, and then the proof rightly goes through."""
    topics = {topic(f"{e['name']}({','.join(x['type'] for x in e['inputs'])})").to_bytes(32, "big") for e in build["abi"] if e["type"] == "event"}
    i, wanted = 0, {x for x in topics if x in runtime} or {bytes.fromhex(x).lstrip(b"\0") for x in build["methods"].values()}
    while i < len(runtime):
        n = runtime[i] - 0x5F if 0x60 <= runtime[i] <= 0x7F else 0
        said = runtime[i + 1:i + 1 + n]
        if said in wanted:
            at = creation.find(runtime[:i + 33])
            if at < 0:
                return None
            change = lambda code, k: code[:k] + bytes([code[k] ^ 1]) + code[k + 1:]
            return change(runtime, i + 1), change(creation, at + i + 1)
        i += 1 + n
    return None


def tried(place, seconds, spoil, drafts=False):
    """The result for one build."""
    name, began = f"{place.parent.name}/{place.name}", time.time()
    build = json.loads((place / "build.json").read_text())

    def result(status, why=None):
        return name, {"status": status, **({"why": why} if why else {}), "seconds": round(time.time() - began)}

    if not drafts and not (source := specification(build)):
        return result("no specification")
    with tempfile.TemporaryDirectory(prefix="hence-score-") as folder:
        folder = Path(folder)
        if drafts:
            link, source = folder / "none", folder / f"{place.parent.name}.hence"
            try:
                said = subprocess.run([sys.executable, "-B", "-m", "backend.lift", "draft", place], cwd=ROOT, text=True, capture_output=True, timeout=120)
            except subprocess.TimeoutExpired:
                return result("not lifted", ["no draft after 120 seconds"])
            if said.returncode:
                return result("not lifted", said.stderr.strip().splitlines()[-1:])
            if gaps := [x.partition("// TODO ")[2] for x in said.stdout.splitlines() if "// TODO " in x]:
                return result("draft with gaps", gaps[:1])
            source.write_text(said.stdout)
        else:
            link = source.with_suffix(".link.json")
            text, source = source.read_text(), folder / source.name
            source.write_text(decoded(text, place.name))
        if spoil:
            codes = spoiled(*(bytes.fromhex((place / f"{x}.hex").read_text()) for x in ("runtime", "creation")), build)
            if not codes:
                return result("not changed")
            (folder / "input").mkdir()
            for x, code in zip(("runtime", "creation"), codes):
                (folder / f"input/{x}.hex").write_text(code.hex() + "\n")
            (folder / "input/build.json").write_text(json.dumps(build))

        def run(*command, limit=120):
            return subprocess.run([sys.executable, "-B", *map(str, command)], cwd=ROOT, text=True, capture_output=True,
                                  timeout=limit)

        try:
            said = run("-m", "backend.lift", "lift", folder / "input" if spoil else place, "-o", folder / "work")
            if said.returncode:
                return result("not lifted", said.stderr.strip().splitlines()[-1:])
            if link.exists():
                (folder / "work/link.json").write_text(link.read_text())
            said = run("-m", "backend.lift", "link", folder / "work", source, "-o", folder / "package")
            if said.returncode:
                return result("not linked", said.stderr.strip().splitlines()[-1:])
        except subprocess.TimeoutExpired:
            return result("not lifted", ["no end after 120 seconds"])
        try:
            said = run("scripts/core.py", "verify", source, folder / "package", "--json", "--jobs", 1, limit=seconds)
        except subprocess.TimeoutExpired:
            return result("time")
        if said.returncode == 0:
            return result("verified")
        try:
            report = json.loads(said.stdout)
        except ValueError:
            raise RuntimeError(f"{name}: {(said.stderr or said.stdout).strip()[-400:]}")
        rows = collections.Counter(f"{x.get('method')}, {x.get('path') or 'pc ' + str(x.get('pc'))}: {x['goal'][:160]}"
                                   for x in report["open"])
        return result("open" if report["reason"] == "condition" else "refused",
                      {"reason": report["reason"], "open": len(report["open"]), "first": [k for k, _ in rows.most_common(6)],
                       "methods": sorted({str(x.get("method") or "the whole contract").split("(")[0] for x in report["open"]})})


def table(results):
    """One line for each compiler and way, one column for each contract."""
    contracts = sorted({k.split("/")[0] for k in results})
    rows = collections.defaultdict(lambda: collections.defaultdict(collections.Counter))
    for k, r in results.items():
        name, build = k.split("/")
        rows["-".join(build.split("-")[:3])][name][r["status"]] += 1
    out = ["| Compiler | " + " | ".join(contracts) + " |", "| --- |" + " --- |" * len(contracts)]
    for way in sorted(rows):
        cells = [f"{c['verified']}/{sum(c.values())}" if (c := rows[way][name]) else "" for name in contracts]
        out.append(f"| {way} | " + " | ".join(cells) + " |")
    total = collections.Counter(r["status"] for r in results.values())
    return "\n".join(out + ["", ", ".join(f"{x} {total[x]}" for x in ORDER if total[x]) + f", of {len(results)}"])


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("patterns", nargs="*")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--seconds", type=int, default=300)
    parser.add_argument("--drafts", action="store_true")
    parser.add_argument("--spoil", action="store_true")
    parser.add_argument("-o", "--output", type=Path)
    parser.add_argument("--against", type=Path)
    a = parser.parse_args()
    places = [p.parent for p in sorted(FOLDER.glob("*/*/build.json"))
              if not a.patterns or any(x in f"{p.parent.parent.name}/{p.parent.name}/" for x in a.patterns)]
    if not places:
        parser.error("no such build")
    results = {}

    def store():
        if a.output:
            a.output.write_text(json.dumps({"schema": "hence.compiled.score.v1", "spoiled": a.spoil, "drafts": a.drafts, "builds": dict(sorted(results.items()))}, indent=1) + "\n")

    with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
        for done in concurrent.futures.as_completed([pool.submit(tried, p, a.seconds, a.spoil, a.drafts) for p in places]):
            name, r = done.result()
            results[name] = r
            store()     # a run can be ended from outside
            why = r.get("why", "")
            first = why["first"][0] if isinstance(why, dict) and why["first"] else " ".join(why) if isinstance(why, list) else why
            # The first row says nothing about the others, so their number and their methods stand before it.
            many = f" ({why['open']} rows: {', '.join(why['methods'])})" if isinstance(why, dict) else ""
            print(f"{name}: {r['status']}{many}, {r['seconds']} s{f', {first}' if first else ''}"[:400], flush=True)
    results = dict(sorted(results.items()))
    store()
    print(table(results))
    bad = [f"{k}: verified, although {'a byte was changed' if a.spoil else 'its compiler made a mistake'}"
           for k, r in results.items() if r["status"] == "verified" and (a.spoil or k in WRONG and not a.drafts)]
    if a.against:
        old = json.loads(a.against.read_text())["builds"]
        bad += [f"{k}: was verified, now {r['status']}" for k, r in results.items()
                if old.get(k, {}).get("status") == "verified" and r["status"] != "verified"]
    print("\n".join(bad), end="\n" if bad else "")
    return bool(bad)


if __name__ == "__main__":
    sys.exit(main())
