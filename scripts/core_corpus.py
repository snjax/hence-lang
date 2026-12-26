#!/usr/bin/env python3
"""Which specifications does the Core engine prove without any help, and is any proof lost?

Each source is parsed, compiled by the stock backend and given to `core_runtime`.
Nothing here is specific to a contract. This is the measure of generality;
untrusted/core_suite.py decides about milestones. The tactics run compiled if
scripts/core_native.py has made a library of them.

tests/core/corpus.json has the expected result of each source: "language" or "compiler" if one of
them refuses it, "open" or "timeout" if there is no proof, or "proved". A source that gets less far
than that is a loss, and the run fails and names it. A proof that ran out of time is tried once more
when all others have ended. A source that gets further is reported and does not fail. Then store the
new result with --write.

Usage: core_corpus.py [--whole] [--jobs N] [--seconds S] [--out DIR] [--write] [SOURCE ...]
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT/"scripts")]
import core
from backend.core import codegen, ir, stock

# All examples outside of examples/core, and specifications that were written without running Hence. A file that only declares interfaces is none.
CORPUS = [p for d in ("examples", "tests/auto", "tests/formula") for p in sorted((ROOT/d).rglob("*.hence"))
          if not p.is_relative_to(ROOT/"examples/core") and re.search(r"^(contract|library)\b", p.read_text(), re.M)]
STORE = ROOT/"tests/core/corpus.json"
# How far a source gets. A proof that ends with open conditions is as far as one without an answer.
FAR = {"crash": 0, "language": 0, "compiler": 1, "open": 2, "timeout": 2, "proved": 3}


def text(source, output, whole):
    """The Lean file of the package, as scripts/core.py writes it. Without `whole` it proves only
    the runtime code, which is faster: no constructor and no list of reasons."""
    file = core.certificate(core.Part("", source, output.creation, output.runtime, output.hints), [], 2**24, False)
    if not whole:
        head, rest = file.split("\ncore_verified ")
        loops = " loops hints" if rest.split("\n")[0].endswith(" loops hints") else ""
        file = f"{head}\ncore_runtime verified for package{loops}\nend Certificate\n"
    return file


def name(path):
    path = path.resolve()
    return str(path.relative_to(ROOT) if path.is_relative_to(ROOT) else path)


def attempt(path, out, seconds, whole, threads=2):
    spec = subprocess.run(["lake", "env", "lean", "--run", "scripts/core_spec.lean", str(path)],
                          cwd=ROOT, capture_output=True, text=True)
    if spec.returncode:
        return "language", (spec.stderr or spec.stdout).strip().splitlines()[-1][:90]
    try:
        output = codegen.compile(stock.lower(json.loads(spec.stdout))[0], codegen.Options(packing=False))
    except Exception as e:
        return "compiler" if isinstance(e, ir.IRError) else "crash", f"{type(e).__name__}: {str(e)[:80]}"
    # Several sources have the same name in different folders, and they run at the same time.
    file = out/(name(path).strip("/").replace("/", "-").removesuffix(".hence")+".lean")
    file.write_text(text(core.joined(path), output, whole))
    start = time.monotonic()
    try:
        # Lean starts solvers, so the limit has to end the whole group.
        native = core.running()
        run = subprocess.Popen(["lean", *native, str(file)], cwd=ROOT, stdout=subprocess.PIPE, text=True,
                               stderr=subprocess.STDOUT, start_new_session=True,
                               env={**core.environment(), "LEAN_NUM_THREADS": str(threads)})
        said, _ = run.communicate(timeout=seconds)
    except subprocess.TimeoutExpired:
        os.killpg(run.pid, signal.SIGKILL)
        run.wait()
        return "timeout", f"{len(output.runtime)} B"
    size = f"{len(output.runtime)} B, {time.monotonic()-start:.0f} s"
    file.with_suffix(".log").write_text(said)
    if run.returncode == 0:
        return "proved", size
    count = re.search(r"(\d+) open conditions", said)
    first = re.search(r"error[^:]*: (.*)", said)
    return "open", f"{count[1] if count else '?'} conditions, {size}, {first[1][:80] if first else 'no message'}"


def compare(rows, known, every=()):
    """What got less far than its stored result, and what got further. EVERY names the sources that need a result."""
    lost = [f"{x} has no stored result" for x in every if x not in known]
    lost += [f"{x} has a stored result and no source" for x in known if every and x not in every]
    lost += [f"{x} was {known[x]} and is {rows[x]} now" for x in rows if x in known and FAR[rows[x]] < FAR[known[x]]]
    return lost, [f"{x} was {known[x]} and is {rows[x]} now" for x in rows if x in known and FAR[rows[x]] > FAR[known[x]]]


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--whole", action="store_true", help="prove the whole certificate, with the constructor")
    ap.add_argument("sources", nargs="*", type=Path)
    ap.add_argument("--jobs", type=int, default=6)
    ap.add_argument("--seconds", type=int, default=300, help="limit for one proof (default: %(default)s)")
    ap.add_argument("--out", type=Path, help="keep the Lean files and logs here")
    ap.add_argument("--tactics", choices=("compiled", "interpreted"), default="compiled")
    ap.add_argument("--write", action="store_true", help="store the results")
    args = ap.parse_args(argv)
    core.core_solvers.find()
    core.tactics(args.tactics, "core_corpus")
    known = json.loads(STORE.read_text()) if STORE.exists() else {}
    sources = args.sources or CORPUS
    threads = int(os.environ.get("LEAN_NUM_THREADS") or os.cpu_count() or 2)
    with tempfile.TemporaryDirectory() as tmp:
        out = (args.out or Path(tmp)).resolve()
        out.mkdir(parents=True, exist_ok=True)
        rows = {}
        with ThreadPoolExecutor(args.jobs) as pool:
            for path, (result, detail) in zip(sources, pool.map(lambda p: attempt(p, out, args.seconds, args.whole), sources)):
                rows[name(path)] = result
                print(f"{name(path):45} {result:9} {detail}", flush=True)
        for path in sources:
            if rows[name(path)] == "timeout" and known.get(name(path)) != "timeout":
                rows[name(path)], detail = attempt(path, out, args.seconds, args.whole, threads)
                print(f"{name(path):45} {rows[name(path)]:9} {detail}, alone", flush=True)
    lost, more = ([], []) if args.write else compare(rows, known, () if args.sources else [name(p) for p in CORPUS])
    if args.write:
        STORE.write_text(json.dumps({x: r for x in map(name, CORPUS) if (r := (known | rows if args.sources else rows).get(x))}, indent=1)+"\n")
    for title, some in ("better, store it with --write", more), ("LOST", lost):
        for x in some:
            print(f"{title}: {x}")
    counts = {r: list(rows.values()).count(r) for r in FAR if r in rows.values()}
    print(json.dumps({"total": len(rows), **counts, "lost": len(lost), "tactics": "compiled" if core.compiled else "interpreted"}))
    return bool(lost)


if __name__ == "__main__":
    raise SystemExit(main())
