"""Rebuild a mixed word query from source and compare linked image and lifted trace."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import sys
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend import checked, fixed, fixed_calls, fixed_mixed_queries as mixed, generate, lift_graph, three_pool


def rejected(f, reason):
    try:
        f()
    except (ValueError, RuntimeError) as exc:
        assert reason in str(exc), exc
    else:
        raise AssertionError("accepted invalid mixed query: " + reason)


def integrated(linked):
    ns = "FormalEVM.DSL.ThreePool.Math."
    kernels = {(ns + "ramp", None): ("ramp", 5), (ns + "getD", None): ("getD", 4)}
    plan = mixed.load("FormalEVM.ThreePool.Storage", "FormalEVM.DSL.ThreePool.methods",
                      [1], "FormalEVM.ThreePool.storage", kernels)
    row, = plan.rows
    assert row.name == "get_virtual_price"
    generate_body = three_pool.generate_body

    def inferred(image, methods, events):
        generate_body(image, methods, events)
        src, part = image.source, generate.Image()

        def arm(name):
            _, count, view = methods[name]
            assert view and count == len(row.inputs)
            end = src.index(name + ".body:") + 1
            part.emit(" ".join(src[src.index(name + ":"):end]))

        plan.emit(row.name, arm, part.emit, lookup=three_pool.external().lookup,
                  helper=("amp", "ramp", three_pool.amplification()),
                  sites=("virtualA", "virtual", "priceSupply"))
        src[src.index(row.name + ":"):src.index("calc_token_amount:")] = part.source

    baseline = three_pool.runtime()
    with patch.object(three_pool, "generate_body", inferred):
        candidate = three_pool.runtime()
    assert candidate == baseline, "different linked bytes, labels or dispatch mode"
    code, labels, _ = candidate
    anchor = min(labels[k] for k in ("getD", "solveY", "ramp"))
    assert three_pool.regions.image(code, anchor) in (ROOT / "FormalEVM/ThreePool/Code.lean").read_text()
    targets = {labels["ramp"]: ("amplifier", 5), labels["getD"]: ("invariantD", 4)}
    trace = lift_graph.lift(code, labels[row.name + ".body"], kernels=targets).lean("Remote")
    assert trace in (ROOT / "FormalEVM/ThreePool/VirtualHints.lean").read_text()
    if linked:
        fixed._lake("build", "FormalEVM.ThreePool.Virtual")
    print(f"Matched {len(code)} linked bytes, all labels, dispatch mode and virtual price trace")


SOURCE = """
import FormalEVM.IR.Auto.InferMixedQueries
import FormalEVM.DSL.Fixed.Syntax
open FormalEVM DSL.Fixed IR.Auto
open scoped DSL.Fixed

structure Meter where
  capacity : Nat
  peer : Nat

def storage (s : Meter) := [s.peer, s.capacity]
def adjust (capacity n : Nat) : Option Nat := DSL.Checked.add capacity n

def entries : List (Endpoint Meter) := api (s, _msg) {
  view sample(n: uint256) : uint256 => do
    let bound ← adjust s.capacity n
    let units ← readWord s.peer "units" []
    return ← DSL.Checked.div (← DSL.Checked.sub bound units) 7
}
def plans := infer_mixed_queries entries selecting [0] using storage kernels [adjust]
#eval IO.println (Lean.toJson plans).compress
"""


def synthetic():
    kernels = {("adjust", None): ("adjusted", 2)}

    def infer(source):
        return json.loads(fixed._lake("env", "lean", "--stdin", source=source))

    def image_of(data, expected, reads=1, **kwargs):
        def lookup(slot, tag):
            if (slot, tag) != expected:
                raise ValueError("wrong external binding")
            return "units"

        plan = mixed.Queries.parse(data, kernels)
        im = generate.Image()
        im.emit("STOP reject: DEST 0 0 REVERT reply: DEST 0 STORE 32 0 RETURN")
        plan.emit("sample", lambda name: im.emit(name + ":"), im.emit, lookup=lookup, **kwargs)
        # Synthetic kernel boundary. Only the real linked image above checks kernel proofs.
        checked.compile_ast(2, ("add", ("arg", 0), ("arg", 1))).emit(im, label="adjusted")
        im.emit(fixed_calls.Call(*expected, (), "word").read("units", jump="read"))
        im.emit("read: DEST GAS STATICCALL ISZERO @reject JUMPI RETURNDATASIZE 32 XOR @reject JUMPI "
                "0 MLOAD SWAP1 JUMP")
        code = im.link()
        trace = lift_graph.lift(code, im.labels["sample"],
                                kernels={im.labels["adjusted"]: ("adjusted", 2)}).lean("Remote")
        assert trace.count(".invoke") == reads and ".kernel adjusted" in trace and ".calc .sub" in trace
        return code

    data = infer(SOURCE)
    row, = data
    steps = row["steps"]
    assert steps[0]["call"]["args"] == [["slot", 1], ["arg", 0]]
    assert steps[2:] == [{"calc": ["sub", ["temp", 0], ["temp", 1]]},
                         {"calc": ["div", ["temp", 2], ["lit", 7]]}]
    slot, tag = expected = tuple(steps[1]["read"])
    assert slot == 0
    original = image_of(data, expected)
    twice = infer(SOURCE.replace('    return ←', '    let scale ← readWord s.peer "units" []\n    return ←')
                  .replace("units) 7", "units) scale"))
    assert image_of(twice, expected, reads=2) != original
    rejected(lambda: image_of(twice, expected, sites=("a", "b", "b")), "fresh return site")
    changed = infer(SOURCE.replace("[s.peer, s.capacity]", "[s.capacity, s.peer]")
                    .replace('"units"', '"occupied"').replace("units) 7", "units) 9"))
    second, = changed
    other_slot, other_tag = second["steps"][1]["read"]
    assert other_slot == 1 and other_tag != tag
    assert second["steps"][0]["call"]["args"][0] == ["slot", 0]
    assert second["steps"][-1]["calc"][-1] == ["lit", 9]
    assert image_of(changed, (other_slot, other_tag)) != original
    rejected(lambda: image_of(changed, expected), "wrong external binding")
    rejected(lambda: image_of(data, (slot, tag ^ 1)), "wrong external binding")
    rejected(lambda: infer(SOURCE.replace('"units" []', '"units" [_msg.self]')), "strict nullary")
    broken = deepcopy(data)
    broken[0]["steps"][-1]["calc"][1] = ["temp", 3]
    rejected(lambda: image_of(broken, expected), "expected a word below")
    skipped = deepcopy(data)
    skipped[0]["steps"][2]["calc"][1] = ["arg", 0]
    rejected(lambda: image_of(skipped, expected), "unused partial computation")
    print("Matched one and two reads, reordered fields and changed arithmetic, rejected invalid plans")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--linked", action="store_true", help="build the independent linked proof")
    integrated(cli.parse_args().linked)
    synthetic()
