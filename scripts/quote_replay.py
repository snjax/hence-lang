"""Replay DSL-derived static selectors, quote paths and price bindings in Lean."""
import argparse
import json
from pathlib import Path
import subprocess

from market_replay import ROOT, check, lake_build, market, segments

exchange = market.exchange
DEFAULT = ROOT / "examples/historical/Exchange.fem"
MODULE = "FormalEVM.IR.Auto.QuoteReplay"


def certificate(source, surface, code, labels, mode):
    """The only executable proof hints are derived locally from the input."""
    init = exchange.lp.creation({"slots": [], "initial": []}, {}, code)
    header = exchange.lean_module("Quoted", code, init, labels["reject"])
    header = header.replace("backend/quoted.py", "scripts/quote_replay.py")
    header = header.replace("import FormalEVM.EVM.Machine", f"import {MODULE}")
    header = header.replace("by decide +kernel", "by native_decide")
    header = header.replace("end FormalEVM.Quoted", "")
    pick = "." + mode if isinstance(mode, str) else f".divisor {mode}"
    rows = exchange.entries(surface)
    entries = ", ".join(f"⟨{tag},{labels[name]}⟩" for name, (tag, _) in rows.items())
    query, reply = labels["query"], labels["reply"]
    descriptors, proofs = [], []
    guard = segments.segment("amount", labels["reserve"], query, "r", code=code)
    for index, q in enumerate(surface["quotes"]):
        name, direction, exact = q["name"], q["direction"], q["exact"]
        start, resume = labels[name + ".body"], labels[name + ".price"]
        price = labels[{"input": "priceInput", "output": "priceOutput"}[exact]]
        descriptors.append(f"def q{index} : Route := ⟨{json.dumps(name)}, .{direction}, .{exact}, "
                           f"⟨{rows[name][0]}, {labels[name]}⟩, {resume}, {price}⟩")
        proofs.append(segments.segment(f"jump{index}", start, resume, "", code=code))
        proofs.append(f"""theorem route{index} : Routed code plan q{index} {query} {reply} where
  member := by decide
  selector := by native_decide
  gate := by native_decide
  path := fun i e s => Storage.join (jump{index} i e s) (amount i e s {resume})
  resume := by native_decide
""")
    spec = f"""open EVM IR IR.Auto.QuoteReplay
set_option maxHeartbeats 4000000
set_option maxRecDepth 48000

def raw : List Nat := {json.dumps(source, ensure_ascii=False)}.toUTF8.data.toList.map UInt8.toNat
def plan : Bucket.Plan := ⟨{pick}, [{entries}], none, .indexed⟩
"""
    result = f"""def quotes := [q0, q1, q2, q3]

theorem replay : Certificate raw code plan quotes {query} {reply} where
  parsed := by native_decide
  checked := by native_decide
  closed := rfl
  reject := by native_decide
  balance := by native_decide
  paths := by
    intro r h
    simp only [quotes, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact route0
    · exact route1
    · exact route2
    · exact route3

end FormalEVM.Quoted
"""
    return "\n".join([header, spec, *descriptors, guard, *proofs, result])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", nargs="?", type=Path, default=DEFAULT)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    source = args.source.read_text()
    surface = exchange.surface(source)
    text = certificate(source, surface, *exchange.runtime(surface))
    lake_build.build(MODULE)
    try:
        check(text)
    except subprocess.CalledProcessError as error:
        raise SystemExit(error.stdout + error.stderr) from error
    if args.output:
        args.output.write_text(text)
    print("ABI and four quote paths through the amount gate verified (Lean + native_decide)")


if __name__ == "__main__":
    main()
