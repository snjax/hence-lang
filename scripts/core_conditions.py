#!/usr/bin/env python3
"""Count the conditions that Lean has to prove about the runtime of a contract, without proving any.

    python3 -B scripts/core_conditions.py SOURCE [TEXT]     with TEXT only the methods whose signature contains it

A path runs through the bytecode from an entry, or from a cut where the walk goes on, to the next end. An end is
a return, a revert, the arrival at the head of a loop or at a place where paths meet, or the end of a round. Each
end is one condition. The executor of the prover finds them, so this is the number that a proof has to deal with.
The field `paths` in the gas claims is another number: it counts what the compiler walks to find the most gas.
"""
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "scripts")]
import core
from backend.core import codegen, stock

COUNT = """open Exec in
#eval show IO Unit from do
  match %s with
  | .error e => IO.println s!"error {e}"
  | .ok cuts =>
    for w in Exec.ways spec do
      let name := match w with
        | .brief => "calldata without a selector" | .unknown => "unknown selector" | .method m => m.canonical | .receive _ => "receive()"
      match Exec.exec (package.code.cutting cuts) 1000000 (w.route spec).start with
      | .error e => IO.println s!"error {name}: {e}"
      | .ok ends =>
        let at_ := fun f => (ends.filter fun l => f l.owed).length
        IO.println s!"{ends.length} {at_ (· matches some (.start ..))} {at_ (· matches some (.round ..))} {name}"
end Certificate"""


def main():
    source, text = Path(sys.argv[1]), sys.argv[2] if len(sys.argv) > 2 else ""
    out = codegen.compile(stock.lower(json.loads(core.specification(source.resolve())))[0], codegen.Options(packing=False))
    lean = core.certificate(core.Part("", core.joined(source), out.creation, out.runtime, out.hints), [], core.BLOCK, False)
    cuts = "Exec.Hint.cuts hints" if "def hints : String" in lean else "Except.ok (ε := String) ([] : List Exec.Cut)"
    # Neither proofs nor the search for the cost of unknown selectors.
    lean = re.sub(r"(?m)^core_(verified|report) .*\n", "", re.sub(r"(?m)^core_idle .*\n", "def idle : Nat := 0\n", lean))
    lean = lean.replace("end Certificate", COUNT % cuts)
    with TemporaryDirectory(prefix="hence-conditions-") as tmp:
        path = Path(tmp) / "Count.lean"
        path.write_text(lean)
        said, err, code = core.lean(path)
    rows = [m.groups() for m in re.finditer(r"(?m)^(\d+) (\d+) (\d+) (.*)$", said)]
    faults = re.findall(r"(?m)^error .*$", said)
    if code or faults or not rows:
        raise SystemExit("\n".join(faults) or said + err)
    rows = [(int(n), int(a), int(r), name) for n, a, r, name in rows if text in name]
    for n, arrivals, rounds, name in rows:
        print(f"{n:6} {name}" + (f"  ({arrivals} arrivals at cuts, {rounds} rounds)" if arrivals + rounds else ""))
    print(f"{sum(r[0] for r in rows):6} conditions, {len(out.runtime)} bytes")


if __name__ == "__main__":
    main()
