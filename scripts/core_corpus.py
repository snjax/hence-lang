#!/usr/bin/env python3
"""How many specifications does the Core engine prove without any help?

Each source is parsed, compiled by the stock backend and given to `core_runtime`.
An example of an older engine that was converted for Core counts in its new form.
Nothing here is specific to a contract. This is the measure of generality, not a
release check: untrusted/core_suite.py decides about milestones. The tactics run
compiled if scripts/core_native.py has made a library of them.

Usage: core_corpus.py [--whole] [--jobs N] [--seconds S] [--out DIR] [SOURCE ...]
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
from backend.core import codegen, stock
from core_migrate import current

CORPUS = [ROOT/"examples/fixed/Token.hence", *sorted((ROOT/"examples/auto").glob("*.hence"))]


def text(source, output, whole):
    """The Lean file of the package, as scripts/core.py writes it. Without `whole` it proves only
    the runtime code, which is faster: no constructor and no list of reasons."""
    file = core.certificate(core.Part("", source, output.creation, output.runtime, output.hints), [], 2**24, False)
    if not whole:
        head, rest = file.split("\ncore_verified ")
        loops = " loops hints" if rest.split("\n")[0].endswith(" loops hints") else ""
        file = f"{head}\ncore_runtime verified for package{loops}\nend Certificate\n"
    return file


def attempt(path, out, seconds, whole):
    spec = subprocess.run(["lake", "env", "lean", "--run", "scripts/core_spec.lean", str(path)],
                          cwd=ROOT, capture_output=True, text=True)
    if spec.returncode:
        return "language", (spec.stderr or spec.stdout).strip().splitlines()[-1][:90]
    try:
        output = codegen.compile(stock.lower(json.loads(spec.stdout))[0], codegen.Options(packing=False))
    except Exception as e:
        return "compiler", f"{type(e).__name__}: {str(e)[:80]}"
    file = out/f"{path.stem}.lean"
    file.write_text(text(core.joined(path), output, whole))
    start = time.monotonic()
    try:
        # Lean starts solvers, so the limit has to end the whole group.
        native = [f"--load-dynlib={core.compiled}"] if core.compiled else []
        run = subprocess.Popen(["lean", *native, str(file)], cwd=ROOT, stdout=subprocess.PIPE, text=True,
                               stderr=subprocess.STDOUT, start_new_session=True,
                               env={**core.environment(), "LEAN_NUM_THREADS": "2"})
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


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--whole", action="store_true", help="prove the whole certificate, with the constructor")
    ap.add_argument("sources", nargs="*", type=Path, default=CORPUS)
    ap.add_argument("--jobs", type=int, default=6)
    ap.add_argument("--seconds", type=int, default=60, help="limit for one proof")
    ap.add_argument("--out", type=Path, help="keep the Lean files and logs here")
    ap.add_argument("--tactics", choices=("compiled", "interpreted"), default="compiled")
    args = ap.parse_args()
    core.tactics(args.tactics, "core_corpus")
    if missing := core.unsolved():
        raise SystemExit(f"core_corpus: {missing}")
    with tempfile.TemporaryDirectory() as tmp:
        out = (args.out or Path(tmp)).resolve()
        out.mkdir(parents=True, exist_ok=True)
        counts = {}
        with ThreadPoolExecutor(args.jobs) as pool:
            rows = pool.map(lambda p: attempt(current(p), out, args.seconds, args.whole), args.sources)
            for path, (result, detail) in zip(args.sources, rows):
                counts[result] = counts.get(result, 0) + 1
                print(f"{path.stem:18} {result:9} {detail}", flush=True)
        print(json.dumps({"total": len(args.sources), **counts, "tactics": "compiled" if core.compiled else "interpreted"}))


if __name__ == "__main__":
    main()
