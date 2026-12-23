#!/usr/bin/env python3
"""How many specifications does the Core engine prove without any help?

Each source is parsed, compiled by the stock backend and given to `core_runtime`.
An example of an older engine that was converted for Core counts in its new form.
Nothing here is specific to a contract. This is the measure of generality, not a
release check: untrusted/core_suite.py decides about milestones.

Usage: core_corpus.py [--jobs N] [--seconds S] [--out DIR] [SOURCE ...]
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
from backend.core import codegen, stock
from core_migrate import current

CORPUS = [ROOT/"examples/fixed/Token.hence", *sorted((ROOT/"examples/auto").glob("*.hence"))]
PLACE = "({}, ⟨{}, {}⟩)"


def num(x):
    return int(x, 0) if isinstance(x, str) else x


def entry(e):
    if "scalar" in e:
        return f".scalar {[num(x) for x in e['scalar']]}"
    if "direct" in e:
        return f".direct {[num(x) for x in e['direct']]} {e['bits']}"
    return f".hashed {num(e['hashed'])} {e['widths']} {e['fields']}"


def place(row):
    if isinstance(row, dict):
        return PLACE.format(json.dumps(row["table"]), row["entry"], row["field"])
    return PLACE.format(json.dumps(row[0]), row[1], row[2])


def lean(source, output):
    hints = output.hints() if callable(output.hints) else output.hints
    places = hints["places"]
    if isinstance(places, dict):
        places = [{"table": k, **v} if isinstance(v, dict) else [k, *v] for k, v in places.items()]
    gas = [(m["signature"], m["gas"]["max"]) for m in hints["methods"]]
    idle = max([1000, *(g for _, g in gas)])
    layout = hints["layout"]
    text, loops = "", ""
    if hints["loops"]:
        heads = {"cuts": [c for c in hints["cuts"] if c["kind"] == "loop"], "loops": hints["loops"]}
        text, loops = f"def hints : String := {json.dumps(json.dumps(heads))}\n", " loops hints"
    return f"""import Hence.Core.Exec.Verify
open Hence.Core
set_option linter.all false
namespace Corpus
def source : String := {json.dumps(source, ensure_ascii=False)}
core_spec spec := source
def package : Package :=
  {{spec, runtime := hex "{output.runtime.hex()}",
   layout := {{entries := [{", ".join(map(entry, layout["entries"]))}], tagBytes := {layout["tagBytes"]}}},
   places := [{", ".join(map(place, places))}],
   gas := [{", ".join(f"({json.dumps(s)}, {g})" for s, g in gas)}], idle := {idle}}}
{text}core_runtime verified for package{loops}
end Corpus
"""


def attempt(path, out, seconds):
    spec = subprocess.run(["lake", "env", "lean", "--run", "scripts/core_spec.lean", str(path)],
                          cwd=ROOT, capture_output=True, text=True)
    if spec.returncode:
        return "language", (spec.stderr or spec.stdout).strip().splitlines()[-1][:90]
    try:
        output = codegen.compile(stock.lower(json.loads(spec.stdout))[0])
    except Exception as e:
        return "compiler", f"{type(e).__name__}: {str(e)[:80]}"
    file = out/f"{path.stem}.lean"
    file.write_text(lean(path.read_text(), output))
    start = time.monotonic()
    try:
        # Lean runs below lake, so the limit has to end the whole group.
        run = subprocess.Popen(["lake", "env", "lean", str(file)], cwd=ROOT, stdout=subprocess.PIPE, text=True,
                               stderr=subprocess.STDOUT, start_new_session=True,
                               env={**os.environ, "LEAN_NUM_THREADS": "2"})
        text, _ = run.communicate(timeout=seconds)
    except subprocess.TimeoutExpired:
        os.killpg(run.pid, signal.SIGKILL)
        run.wait()
        return "timeout", f"{len(output.runtime)} B"
    size = f"{len(output.runtime)} B, {time.monotonic()-start:.0f} s"
    file.with_suffix(".log").write_text(text)
    if run.returncode == 0:
        return "proved", size
    count = re.search(r"(\d+) open conditions", text)
    first = re.search(r"error[^:]*: (.*)", text)
    return "open", f"{count[1] if count else '?'} conditions, {size}, {first[1][:80] if first else 'no message'}"


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("sources", nargs="*", type=Path, default=CORPUS)
    ap.add_argument("--jobs", type=int, default=6)
    ap.add_argument("--seconds", type=int, default=60, help="limit for one proof")
    ap.add_argument("--out", type=Path, help="keep the Lean files and logs here")
    args = ap.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        out = (args.out or Path(tmp)).resolve()
        out.mkdir(parents=True, exist_ok=True)
        counts = {}
        with ThreadPoolExecutor(args.jobs) as pool:
            rows = pool.map(lambda p: attempt(current(p), out, args.seconds), args.sources)
            for path, (result, detail) in zip(args.sources, rows):
                counts[result] = counts.get(result, 0) + 1
                print(f"{path.stem:18} {result:9} {detail}", flush=True)
        print(json.dumps({"total": len(args.sources), **counts}))


if __name__ == "__main__":
    main()
