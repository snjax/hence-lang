"""Compile Core IR, or a parsed Core specification, to bytecode and hints.

    python3 -m backend.core FILE [CHILD ...] [-o DIR] [--runs N] [--packing]

FILE is IR in text or JSON form or the JSON of a parsed specification. Files of
the contracts that it creates follow. DIR receives creation.hex, runtime.hex,
hints.json and ir.json. The summary ends with what a certificate has to prove
because the bytecode does not check it.
"""
import argparse
import json
from pathlib import Path

from . import codegen, ir, stock

ap = argparse.ArgumentParser(prog="python3 -m backend.core", description=__doc__,
                             formatter_class=argparse.RawDescriptionHelpFormatter)
ap.add_argument("file")
ap.add_argument("children", nargs="*")
ap.add_argument("-o", "--output", type=Path)
ap.add_argument("--runs", type=int, default=200, help="expected calls per deployment")
ap.add_argument("--packing", action="store_true", help="share storage words between narrow fields")
a = ap.parse_args()
options = codegen.Options(runs=a.runs, packing=a.packing)
library = {}
for f in [*reversed(a.children), a.file]:       # a child may create the ones after it
    program, notes = stock.load(f)
    out = library[program.name] = codegen.compile(program, options, library=library)
if a.output:
    a.output.mkdir(parents=True, exist_ok=True)
    (a.output/"creation.hex").write_text(out.creation.hex()+"\n")
    (a.output/"runtime.hex").write_text(out.runtime.hex()+"\n")
    (a.output/"hints.json").write_text(json.dumps(out.hints, indent=1)+"\n")
    (a.output/"ir.json").write_text(json.dumps(ir.to_json(program), indent=1)+"\n")
print(f"{program.name}: runtime {len(out.runtime)} bytes, creation {len(out.creation)} bytes")
for m in out.hints["methods"]:
    print(f"  {m['signature']}: at most {m['gas']['max']:,} gas" if m["gas"]["max"] is not None
          else f"  {m['signature']}: no gas bound, {m['gas']['why']}")
for n in notes:
    print(f"  to prove: {n}")
