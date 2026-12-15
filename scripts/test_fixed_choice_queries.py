"""Recompile a boolean choice of checked paths, including its linked remote read."""
import argparse
from copy import deepcopy
import json
from unittest.mock import patch

from test_fixed_mixed_queries import ROOT, rejected
from backend import checked, fixed, fixed_calls, fixed_choice_queries as choices, generate, lift_graph, three_pool


def integrated(linked):
    ns = "FormalEVM.DSL.ThreePool.Math."
    kernels = {(ns + "ramp", None): ("ramp", 5), (ns + "getD", None): ("getD", 4)}
    plan = choices.load("FormalEVM.ThreePool.Storage", "FormalEVM.DSL.ThreePool.methods",
                        [2], "FormalEVM.ThreePool.storage", kernels)
    row, = plan.rows
    assert (row.name, row.width, row.flag) == ("calc_token_amount", 4, 3)
    generate_body = three_pool.generate_body

    def inferred(image, methods, events):
        generate_body(image, methods, events)
        src, part = image.source, generate.Image()

        def arm(name, guard):
            _, count, view = methods[name]
            assert view and count == row.width
            end = src.index(name + ".body:") + 1
            part.emit(" ".join(src[src.index(name + ":"):end]))
            part.emit(guard)

        plan.emit(row.name, arm, part.emit, lookup=three_pool.external().lookup,
                  helper=("amp", "ramp", three_pool.amplification()),
                  sites=("estimateA", "estimate0", "estimate1", "estimateSupply"),
                  branches=("plus", "estimate", "lpDifference"),
                  scratch=choices.Scratch((128, 224, 256, 160), 320, 416))
        src[src.index(row.name + ":"):src.index("calc_withdraw_one_coin:")] = part.source

    baseline = three_pool.runtime()
    with patch.object(three_pool, "generate_body", inferred):
        candidate = three_pool.runtime()
    assert candidate == baseline, "different linked bytes, labels or dispatch mode"
    code, labels, _ = candidate
    anchor = min(labels[k] for k in ("getD", "solveY", "ramp"))
    assert three_pool.regions.image(code, anchor) in (ROOT / "FormalEVM/ThreePool/Code.lean").read_text()
    targets = {labels["ramp"]: ("amplifier", 5), labels["getD"]: ("invariantD", 4)}
    trace = lift_graph.lift(code, labels[row.name + ".body"], kernels=targets).lean("Remote")
    assert trace in (ROOT / "FormalEVM/ThreePool/EstimateHints.lean").read_text()
    if linked:
        fixed._lake("build", "FormalEVM.ThreePool.Estimate")
    print(f"Matched {len(code)} linked bytes, all labels, dispatch mode and estimate trace")


SOURCE = """
import FormalEVM.IR.Auto.InferChoiceQueries
import FormalEVM.DSL.Fixed.Syntax
open FormalEVM DSL.Fixed IR.Auto
open scoped DSL.Fixed

structure Meter where
  left : Nat
  right : Nat
  peer : Nat

def storage (s : Meter) := [s.peer, s.left, s.right]
def combine (a b : Nat) : Option Nat := DSL.Checked.add a b

def entries : List (Endpoint Meter) := api (s, _msg) {
  view sample(plus: bool, amounts: uint256[2]) : uint256 => do
    let original ← combine s.left s.right
    let a ← (if plus then DSL.Checked.add else DSL.Checked.sub) s.left amounts[0]
    let b ← (if plus then DSL.Checked.add else DSL.Checked.sub) s.right amounts[1]
    let final ← combine a b
    let n ← readWord s.peer "units" []
    let dx ← if plus then DSL.Checked.sub final original else DSL.Checked.sub original final
    return ← DSL.Checked.div dx n
}
def plans := infer_choice_queries entries selecting [0] using storage kernels [combine]
#eval IO.println (Lean.toJson plans).compress
"""


def execute(original, changed):
    """Run both bare bodies, with a real constructor, kernel and strict read."""
    from allowance_fixture import chain, create, encode
    from backend.constructor import creation

    with chain.anvil() as rpc:
        sender = rpc.call("eth_accounts")[0]
        for variation, code in enumerate((original, changed)):
            signature = "supply()" if variation else "units()"
            reader = generate.Image()
            reader.emit(f"0 LOAD 224 SHR {rpc.keccak(signature.encode())[:10]} XOR @fail JUMPI "
                        "3 0 STORE 32 0 RETURN fail: DEST 0 0 REVERT")
            peer = int(create(rpc, sender, reader.link()), 16)
            values = [16, 11, peer] if variation else [peer, 11, 16]
            init = creation(code, [], [(i, "lit", v) for i, v in enumerate(values)])
            client = create(rpc, sender, code, init)
            for flag, a, b, scale, calls in [(1, 9, 8, 2, 1), (0, 9, 8, 2, 1), (1, 0, 0, 1, 1),
                                            (2, 9, 8, 2, 0), (0, 12, 7, 1, 0), (0, 1, 17, 2, 0),
                                            (1, 2**256-1, 0, 2, 0), (1, 2**256-20, 0, 2, 0),
                                            (1, 10, 15, 2**256-1, 1)]:
                args = [a, b, flag, scale] if variation else [flag, a, b]
                tx = {"from": sender, "to": client, "data": "0x00000000" + encode(args)}
                total = (a + b) * (scale if variation else 1)
                expected = (True, "0x" + encode([total//3])) if calls and total < 2**256 else (False, "0x")
                assert rpc.query(tx) == expected, args
                result = rpc.call("debug_traceCall", tx, "latest", {"disableStorage": True})
                assert sum(op["op"] == "STATICCALL" for op in result["structLogs"]) == calls
    print("Checked both synthetic bodies on Anvil, including failure before and after the read")


def synthetic(anvil=False):
    kernels = {("combine", None): ("combined", 2)}

    def infer(source):
        return json.loads(fixed._lake("env", "lean", "--stdin", source=source))

    def image_of(data, expected, **kwargs):
        def lookup(slot, tag):
            if (slot, tag) != expected:
                raise ValueError("wrong external binding")
            return "units"

        plan = choices.Queries.parse(data, kernels)
        im = generate.Image()
        im.emit("@start JUMP reject: DEST 0 0 REVERT reply: DEST 0 STORE 32 0 RETURN start: DEST")
        plan.emit("sample", lambda name, guard: im.emit(f"{name}: {guard}"), im.emit,
                  lookup=lookup, **kwargs)
        checked.compile_ast(2, ("add", ("arg", 0), ("arg", 1))).emit(im, label="combined")
        im.emit(fixed_calls.Call(*expected, (), "word").read("units", jump="read"))
        im.emit("read: DEST GAS STATICCALL ISZERO @reject JUMPI RETURNDATASIZE 32 XOR @reject JUMPI "
                "0 MLOAD SWAP1 JUMP")
        code = im.link()
        trace = lift_graph.lift(code, im.labels["sample"],
                                kernels={im.labels["combined"]: ("combined", 2)}).lean("Remote")
        assert ".invoke" in trace and ".kernel combined" in trace and ".calc .sub" in trace
        return code

    data = infer(SOURCE)
    row, = data
    assert (row["width"], row["flag"]) == (3, 0)
    off, on = row["off"]["steps"], row["on"]["steps"]
    assert off[1]["calc"] == ["sub", ["slot", 1], ["arg", 1]]
    assert on[2]["calc"] == ["add", ["slot", 2], ["arg", 2]]
    assert off[-2]["calc"] == ["sub", ["temp", 0], ["temp", 3]]
    assert on[-2]["calc"] == ["sub", ["temp", 3], ["temp", 0]]
    slot, tag = expected = tuple(on[4]["read"])
    assert slot == 0
    original = image_of(data, expected)
    changed = infer(SOURCE.replace("plus: bool, amounts: uint256[2]",
                                    "amounts: uint256[2], plus: bool, scale: uint256")
                    .replace("s.peer, s.left, s.right", "s.right, s.left, s.peer")
                    .replace('"units"', '"supply"')
                    .replace("DSL.Checked.div dx n", "DSL.Checked.div (← DSL.Checked.mul dx scale) n"))
    second, = changed
    assert (second["width"], second["flag"]) == (4, 2)
    assert second["off"]["steps"][1]["calc"] == ["sub", ["slot", 1], ["arg", 0]]
    assert second["on"]["steps"][-2]["calc"][-1] == ["arg", 3]
    slot2, tag2 = tuple(second["on"]["steps"][4]["read"])
    assert slot2 == 2 and tag2 != tag
    other = image_of(changed, (slot2, tag2))
    assert other != original
    if anvil:
        execute(original, other)
    rejected(lambda: image_of(changed, expected), "wrong external binding")
    rejected(lambda: image_of(data, expected, scratch=choices.Scratch((128, 160, 192), 224, 224)),
             "overlapping scratch")
    rejected(lambda: infer(SOURCE.replace("plus: bool", "plus: bool, more: bool")), "one boolean")
    broken = deepcopy(data)
    broken[0]["off"]["steps"][4]["read"][1] ^= 1
    rejected(lambda: image_of(broken, expected), "incompatible calls")
    broken = deepcopy(data)
    broken[0]["off"]["steps"][2]["calc"][2] = ["arg", 1]
    rejected(lambda: image_of(broken, expected), "incompatible arithmetic")
    print("Matched a two-element array, a relocated choice and an extra argument, rejected invalid merges")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--linked", action="store_true", help="build the linked proof for the complete image")
    cli.add_argument("--anvil", action="store_true", help="also execute both synthetic images on Cancun")
    if not __debug__:
        cli.error("assertions are required")
    args = cli.parse_args()
    integrated(args.linked)
    synthetic(args.anvil)
