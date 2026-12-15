"""Infer Fixed queries from applications of separately certified pure kernels."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import sys
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend import fixed, fixed_queries, generate, lift, three_pool


def integrated(linked):
    ns = "FormalEVM.DSL.ThreePool.Math."
    kernels = {(ns + "ramp", None): ("ramp", 5),
               (ns + "getDy", False): ("getDy", 8),
               (ns + "getDy", True): ("getDyUnderlying", 8)}
    plan = fixed_queries.load("FormalEVM.ThreePool.Storage", "FormalEVM.DSL.ThreePool.methods",
                              [4, 5], "FormalEVM.ThreePool.storage", kernels)
    generate_body = three_pool.generate_body
    quotes = plan.rows

    def inferred(image, methods, events):
        generate_body(image, methods, events)
        src = image.source

        part = generate.Image()

        def arm(name):
            end = src.index(name + ".body:") + 1
            part.emit(" ".join(src[src.index(name + ":"):end]))

        for row in quotes:
            _, count, view = methods[row.name]
            assert view and count == len(row.inputs)
            plan.emit(row.name, arm, part.emit, helper=("amp", "ramp", three_pool.amplification()),
                      site=row.target.label + "Amp")
        src[src.index("get_dy:"):src.index("exchange:")] = part.source

    baseline = three_pool.runtime()
    with patch.object(three_pool, "generate_body", inferred):
        candidate = three_pool.runtime()
    assert candidate == baseline, "different linked bytes, labels or dispatch mode"
    code, labels, _ = candidate
    anchor = min(labels[k] for k in ("getD", "solveY", "ramp"))
    assert three_pool.regions.image(code, anchor) in (ROOT / "FormalEVM/ThreePool/Code.lean").read_text()
    targets = {labels["ramp"]: ("amplifier", 5), labels["getDy"]: ("dyKernel", 8),
               labels["getDyUnderlying"]: ("underlyingKernel", 8)}
    paths = ",\n".join(lift.trace(code, labels[r.name+".body"], query=True, kernels=targets) for r in quotes)
    assert f"[\n{paths}]" in (ROOT / "FormalEVM/ThreePool/QuoteHints.lean").read_text()
    if linked:
        fixed._lake("build", "FormalEVM.ThreePool.Prices")
    print(f"Matched {len(code)} linked bytes, all labels, dispatch mode and both quote traces")


SOURCE = """
import FormalEVM.IR.Auto.InferQueries
import FormalEVM.DSL.Fixed.Syntax
open FormalEVM DSL.Fixed IR.Auto
open scoped DSL.Fixed

structure Inventory where
  units : Nat
  ratio : Nat

def storage (s : Inventory) := [s.ratio, s.units]
def multiplier (i : Nat) := if i = 0 then 8 else 16
def scale (units clock : Nat) : Option Nat := DSL.Checked.add units clock
def cost (price n i j : Nat) : Option Nat := do
  guard (i ≠ j)
  DSL.Checked.add price (← DSL.Checked.mul n (multiplier i))

def entries : List (Endpoint Inventory) := api (s, msg) {
  view compute(n: uint256, left: int128, right: int128) : uint256 => do
    let i ← index left 4
    let j ← index right 5
    let base ← scale s.units msg.time
    return ← cost base n i j
}
def plans := infer_queries entries selecting [0] using storage kernels [scale,cost]
#eval IO.println (Lean.toJson plans).compress
"""


def synthetic():
    kernels = {("scale", None): ("mkPrice", 2), ("cost", None): ("estimate", 4)}

    def infer(source):
        return json.loads(fixed._lake("env", "lean", "--stdin", source=source))

    data = infer(SOURCE)
    try:
        infer(SOURCE.replace("let j ← index right 5", "let j := 0"))
    except RuntimeError as failure:
        assert "every signed input must be checked by index" in str(failure)
    else:
        raise AssertionError("accepted unchecked signed argument")
    row, = data
    assert row["bounds"] == [[1, 4], [2, 5]] and row["different"] == [[1, 2]]
    assert row["shifts"] == [[0, 253]]
    assert row["prepare"]["args"] == [["slot", 1], ["time", 0]]
    assert row["target"]["args"] == [["temp", 0], ["arg", 0], ["arg", 1], ["arg", 2]]
    image = generate.Image()
    image.emit("STOP reject: DEST 0 0 REVERT reply: DEST 0 STORE 32 0 RETURN")
    plan = fixed_queries.Queries.parse(data, kernels)
    mismatched = {"operands": [["slot", 0], ["time", 0]]}
    try:
        plan.emit("compute", image.emit, image.emit, helper=("shared", "mkPrice", mismatched))
    except ValueError as failure:
        assert "shared query operands" in str(failure)
    else:
        raise AssertionError("accepted helper loading a different storage field")
    plan.emit("compute", lambda name: image.emit(name + ":"), image.emit)
    # The synthetic image tests caller layout only. Kernel proofs are checked on the real image.
    image.emit("mkPrice: DEST STOP estimate: DEST STOP")
    code = image.link()
    targets = {image.labels[label]: (label, size) for label, size in kernels.values()}
    trace = lift.trace(code, image.labels["compute"], query=True, kernels=targets)
    assert trace.count(".invoke") == 2 and ".shr" in trace
    weakened, = infer(SOURCE.replace("then 8", "then 1").replace("s.units msg.time", "s.ratio msg.time"))
    assert not weakened["shifts"] and weakened["prepare"]["args"][0] == ["slot", 0]
    branch, = infer(SOURCE.replace("guard (i ≠ j)", "if n = 0 then return 1\n  guard (i ≠ j)"))
    assert not branch["different"] and not branch["shifts"]
    for field, value in (("shifts", [[0, 256]]), ("different", [[3, 1]]), ("bounds", [[1, 4]]),
                         ("prepare", None), ("target", {**row["target"], "flag": True})):
        changed = deepcopy(data)
        changed[0][field] = value
        try:
            fixed_queries.Queries.parse(changed, kernels)
        except ValueError:
            continue
        raise AssertionError(f"accepted malformed {field}")
    print("Reordered inputs, distinct bounds, inline preparation, changed factors and bad plans checked")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="also build the linked ThreePool quote proofs")
    args = parser.parse_args()
    integrated(args.linked)
    synthetic()
