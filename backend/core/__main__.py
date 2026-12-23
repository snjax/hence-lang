"""Compile Core IR, or a parsed Core specification, to bytecode and hints.

    python3 -m backend.core FILE [CHILD ...] [-o DIR] [--runs N] [--packing] [--library ADDRESS]

FILE is IR in text or JSON form or the JSON of a parsed specification. Files of
the contracts that it creates follow. DIR receives creation.hex, runtime.hex,
hints.json and ir.json. The summary ends with what a certificate has to prove
because the bytecode does not check it.

With --library the mathematics that several places share goes to a contract of
its own, which has to be deployed at ADDRESS. Its files are in DIR/library.
"""
import argparse
import json
from pathlib import Path

from . import codegen, ir, placement, stock

ap = argparse.ArgumentParser(prog="python3 -m backend.core", description=__doc__,
                             formatter_class=argparse.RawDescriptionHelpFormatter)
ap.add_argument("file")
ap.add_argument("children", nargs="*")
ap.add_argument("-o", "--output", type=Path)
ap.add_argument("--runs", type=int, help="expected calls per deployment (default: 200). "
                "With it several forms of each method are compiled and compared, which takes longer")
ap.add_argument("--packing", action="store_true", help="share storage words between narrow fields")
ap.add_argument("--library", type=lambda x: int(x, 16), metavar="ADDRESS", help="place shared mathematics in a library")
a = ap.parse_args()
options = codegen.Options(packing=a.packing) if a.runs is None else codegen.Options(runs=a.runs, packing=a.packing, search=True)
library, second = {}, None
for f in [*reversed(a.children), a.file]:       # a child may create the ones after it
    program, notes = stock.load(f)
    if a.library is not None and f == a.file:
        out, second, _ = placement.compile(program, a.library, options, library)
    else:
        out = codegen.compile(program, options, library=library)
    library[program.name] = out
for folder, x in (a.output, out), (a.output and a.output/"library", second):
    if folder and x:
        folder.mkdir(parents=True, exist_ok=True)
        (folder/"creation.hex").write_text(x.creation.hex()+"\n")
        (folder/"runtime.hex").write_text(x.runtime.hex()+"\n")
        (folder/"hints.json").write_text(json.dumps(x.hints, indent=1)+"\n")
        (folder/"ir.json").write_text(json.dumps(ir.to_json(x.program), indent=1)+"\n")
print(f"{program.name}: runtime {len(out.runtime)} bytes, creation {len(out.creation)} bytes")
if second:
    print(f"{second.program.name}: runtime {len(second.runtime)} bytes, creation {len(second.creation)} bytes, at {a.library:#042x}")
for m in out.hints["methods"]:
    print(f"  {m['signature']}: at most {m['gas']['max']:,} gas" if m["gas"]["max"] is not None
          else f"  {m['signature']}: no gas bound, {m['gas']['why']}")
for n in notes:
    print(f"  to prove: {n}")
