#!/usr/bin/env python3
"""The drafts of the compiled contracts against their bytes, by `hence import`, and wrong drafts that it has to notice.

    test_core_import.py [PATTERN]       three builds of each contract, about a minute
    test_core_import.py --all           every build, --jobs 14 for a large machine
    test_core_import.py --all --write   stores the list again
    test_core_import.py --prove ...     lets the checker prove each complete draft, and only prints what comes out

tests/compiled/compared.json has what is left for each build: the methods without a draft and the differences. A build
without any is missing there. tests/forms has small sources with forms that real projects use, one build of each, and the
draft that it gives."""
import argparse
import collections
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
FOLDER, FORMS = ROOT/"tests/compiled", ROOT/"tests/forms"
STORED = FOLDER/"compared.json"
SOME = ("solc-0.8.13-ir-200", "solc-0.8.36-legacy-off", "vyper-0.4.3-venom-gas")


def compare(*args):
    run = subprocess.run([sys.executable, "scripts/core_import.py", *map(str, args), "--json"], cwd=ROOT, capture_output=True, text=True, timeout=600)
    try:
        return json.loads(run.stdout)
    except ValueError:
        return {"verdict": "failed", "error": run.stderr.strip()[-300:]}


def left(report):
    """What the report says in a few words that do not depend on random calls."""
    if "error" in report:
        return [f"{report['verdict']}: {report['error'].splitlines()[-1][:120]}"]
    name = lambda x: x.partition("(")[0].split()[-1]
    return sorted({f"open: {name(x['method'])}" for x in report.get("open", [])} | {f"{x['kind']}: "+(x["draft"] if x["kind"] == "calldata" else name(x["method"]) if x["method"][0] != "(" else x["method"]) for x in report["differences"]}
                  | {f"never succeeds: {name(n)}" for n, x in report["methods"].items() if x.startswith("never")})


def build(folder, prove=False):
    with TemporaryDirectory(prefix="hence-import-") as tmp:
        report = compare(folder, Path(tmp)/"work", *["--prove", "--jobs", "1"]*prove)
        if not prove:
            draft = folder/"draft.hence"
            other = draft.is_file() and draft.read_text() != next((Path(tmp)/"work").glob("*.hence")).read_text()
            return left(report)+["the draft is not the stored one"]*other
        proof = report.get("proof", {"status": report["verdict"]})
        first = next(iter(proof.get("open", [])), {})
        why = proof.get("why") or first and f"{first['method']}, {first['path']}: {first['goal']}"
        print(f"{folder.parent.name}/{folder.name}: {proof['status']}, {proof.get('seconds', 0)} s, {len(proof.get('open', []))} open"+(f", {why}"[:260] if why else ""), flush=True)
        return [proof["status"]]


def wrong(folder):
    """Change one statement of a complete draft at a time. Each change has to be found or to stand in a line that the report calls untried."""
    missed = []
    with TemporaryDirectory(prefix="hence-import-") as tmp:
        work = Path(tmp)/"work"
        before = compare(folder, work)
        file = work/f"{before['contract']}.hence"
        lines = file.read_text().split("\n")
        tried = 0
        for i, x in enumerate(lines):
            for old, new in ((" += ", " -= "), (" -= ", " += "), (" >= ", " > "), (" = ", None), ("emit ", None), ("return true", "return false")):
                if not x.startswith("    ") or old not in x or "let " in x:
                    continue
                file.write_text("\n".join([*lines[:i], x.replace(old, new, 1) if new else "", *lines[i+1:]]))
                after, tried = compare(work), tried+1
                if after["verdict"] in ("same", "partly", "open") and not any(u["line"] == i+1 for u in before.get("untried", [])):
                    missed.append(f"{folder.name}, line {i+1}: {x.strip()} -> {new or 'nothing'}")
        file.write_text("\n".join(lines))
    print(f"{folder.parent.name}/{folder.name}: {tried} wrong drafts, {len(missed)} missed")
    return missed


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("filter", nargs="?", default="", metavar="PATTERN")
    p.add_argument("--all", action="store_true")
    p.add_argument("--write", action="store_true")
    p.add_argument("--prove", action="store_true")
    p.add_argument("--jobs", type=int, default=1)
    a = p.parse_args()
    folders = [f.parent for f in sorted([*FOLDER.glob("*/*/build.json"), *FORMS.glob("*/*/build.json")])
               if re.search(a.filter, str(f.parent)) and (a.all or f.parent.name in SOME or FORMS in f.parents)]
    if not folders:
        sys.exit("no build has this name")
    if a.prove:
        with ThreadPoolExecutor(a.jobs) as pool:
            print(dict(collections.Counter(x for [x] in pool.map(lambda f: build(f, True), folders))))
        return
    with ThreadPoolExecutor(a.jobs) as pool:
        found = {f"{f.parent.name}/{f.name}": x for f, x in zip(folders, pool.map(build, folders))}
        bad = [m for ms in pool.map(wrong, [f for f in folders if not a.all and re.search("(Counter|Token)/solc-0.8.36-legacy-off" if a.filter else "Counter/solc-0.8.36-legacy-off", str(f))]) for m in ms]
    stored = json.loads(STORED.read_text()) if STORED.is_file() else {}
    for contract, rows in sorted(((c, [x for n, x in found.items() if n.startswith(c+"/")]) for c in {n.partition("/")[0] for n in found})):
        why = collections.Counter(w for x in rows for w in x)
        print(f"{contract}: {sum(not x for x in rows)} of {len(rows)} drafts agree with the bytes", *(f"  {n} {w}" for w, n in why.most_common()), sep="\n")
    print(f"{sum(not x for x in found.values())} of {len(found)}")
    if a.write:
        rows = {n: x for n, x in sorted((stored | found).items()) if x}
        STORED.write_text("{\n"+",\n".join(f" {json.dumps(n)}: {json.dumps(x)}" for n, x in rows.items())+"\n}\n")
    else:
        bad += [f"{n}: now {x}, stored {stored.get(n, [])}" for n, x in found.items() if x != stored.get(n, [])]
    for x in bad:
        print("FAIL", x)
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
