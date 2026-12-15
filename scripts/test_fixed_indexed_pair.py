"""Relink both endpoints of an inferred indexed word-pair procedure."""
import argparse
from copy import deepcopy
import json
from unittest.mock import patch

from test_fixed_mixed_queries import ROOT, rejected
from backend import checked, fixed, fixed_calls, fixed_indexed_pair as pair, generate, lift_graph, three_pool


def integrated(linked):
    ns = "FormalEVM.DSL.ThreePool.Math."
    kernels = {(ns + name, None): (name, n) for name, n in (("ramp", 5), ("getD", 4), ("solveY", 4))}
    plan = pair.load("FormalEVM.ThreePool.Storage", "FormalEVM.DSL.ThreePool.methods",
                     [9, 10], "FormalEVM.ThreePool.storage", kernels)
    assert (plan.query, plan.action) == ("calc_withdraw_one_coin", "remove_liquidity_one_coin")
    assert (plan.index, plan.extra, plan.disabled, len(plan.rows[0])) == (1, 1, 19, 3)
    generate_body = three_pool.generate_body

    def inferred(image, methods, events):
        generate_body(image, methods, events)
        src, part = image.source, generate.Image()

        def arm(name):
            _, count, view = methods[name]
            assert view == (name == plan.query)
            assert count == len(plan.inputs) + (0 if view else plan.extra)
            end = src.index(name + ".body:") + 1
            part.emit(" ".join(src[src.index(name + ":"):end]))
            if not view:
                part.emit("1 0 TSTORE")

        def continuation(outputs):
            assert outputs == (608, 640)
            part.emit(" ".join(src[src.index("oneWrite:")+2:src.index("single:")]))

        plan.emit(arm, part.emit, continuation, lookup=three_pool.external().lookup,
                  helper=("amp", "ramp", three_pool.amplification()),
                  sites=("oneAmp", "oneSupply", "oneD", "firstY", "secondY"),
                  branches=("selected", "delta"), entry="single", returns=("oneView", "oneWrite"),
                  scratch=pair.Scratch((128, 192, 160, 224, 256, 416, 640), 320, (608, 640)))
        start, end = src.index(plan.query + ":"), src.index("get_dy:")
        src[start:end] = part.source

    baseline = three_pool.runtime()
    with patch.object(three_pool, "generate_body", inferred):
        candidate = three_pool.runtime()
    assert candidate == baseline, "different linked bytes, labels or dispatch mode"
    code, labels, _ = candidate
    anchor = min(labels[k] for k in ("getD", "solveY", "ramp"))
    assert three_pool.regions.image(code, anchor) in (ROOT / "FormalEVM/ThreePool/Code.lean").read_text()
    targets = {labels["ramp"]: ("amplifier", 5), labels["getD"]: ("invariantD", 4),
               labels["solveY"]: ("solveY", 4)}
    for method, module, effects in ((plan.query, "SingleHints", False), (plan.action, "SingleWriteHints", True)):
        graph = lift_graph.lift(code, labels[method + ".body"], kernels=targets, effects=effects)
        trace = graph.lean("Remote.Sequence" if effects else "Remote")
        assert trace in (ROOT / f"FormalEVM/ThreePool/{module}.lean").read_text()
    if linked:
        fixed._lake("build", "FormalEVM.ThreePool.SingleExit")
    print(f"Matched {len(code)} linked bytes, all labels, dispatch mode and both full endpoint traces")


SOURCE = """
import FormalEVM.IR.Auto.InferIndexedPair
import FormalEVM.DSL.Fixed.Syntax
open FormalEVM DSL.Fixed IR.Auto
open scoped DSL.Fixed

structure Meter where
  stock : Nat
  peer : Nat
  saved : Nat
  paused : Bool

def storage (s : Meter) := [s.peer, s.stock, s.saved, if s.paused then 1 else 0]
def combine (a b : Nat) : Option Nat := DSL.Checked.add a b

def meterPair (s : Meter) (n i : Nat) : Flow (Nat × Nat) := do
  let base ← combine s.stock n
  let fee ← readWord s.peer "units" []
  let amount ← DSL.Checked.div (← DSL.Checked.sub base fee) (if i = 0 then 1 else 3)
  return (amount, ← DSL.Checked.sub base amount)

def entries : List (Endpoint Meter) := api (s, _msg) {
  view sample(n: uint256, i: int128) : uint256 => do
    return (← meterPair s n (← index i 2)).1
  external save(n: uint256, i: int128) => do
    require (!s.paused)
    let j ← index i 2
    let result ← meterPair s n j
    return { state := {s with saved := result.1} }
}
def plans := infer_indexed_pair entries selecting [0,1] using storage kernels [combine]
#eval IO.println (Lean.toJson plans).compress
"""


def run_images(original, changed):
    """Exercise the pair with a toy dispatcher, an actual read and a storage continuation."""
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
            for paused in (0, 1):
                values = [paused, 2, 0, peer] if variation else [peer, 2, 0, paused]
                init = creation(code, [], [(i, "lit", v) for i, v in enumerate(values)])
                client = create(rpc, sender, code, init)
                saved = 0
                for i, n in [(0, 20), (1, 12), (2, 15), (3, 5), (2**256-1, 11), (0, 0), (1, 2**256-1)]:
                    args = [i, n] if variation else [n, i]
                    for writing in (False, True):
                        tx = {"from": sender, "to": client, "gas": hex(500000),
                              "data": ("0x00000001" if writing else "0x00000000") + encode(args)}
                        reads = not (paused and writing) and i < (3 if variation else 2) and n+2 < 2**256
                        success = reads and n >= 1
                        amount = (n-1) // (1 if i == 0 else (5 if variation else 3))
                        view = n+2-amount if variation else amount
                        reply = encode([view]) if success and not writing else ""
                        assert rpc.query(tx) == (success, "0x"+reply), tx
                        result = rpc.call("debug_traceCall", tx, "latest", {"disableStorage": True})
                        assert sum(op["op"] == "STATICCALL" for op in result["structLogs"]) == reads
                        if writing:
                            assert int(rpc.send(tx)["status"], 16) == success
                            if success:
                                saved = amount
                        assert int(rpc.call("eth_getStorageAt", client, "0x2", "latest"), 16) == saved
    print("Both synthetic pairs executed on Anvil, including disabled writes and failures on either side of the read")


def synthetic(anvil):
    def infer(source):
        return json.loads(fixed._lake("env", "lean", "--stdin", source=source))

    def image_of(data, expected, **options):
        def lookup(slot, tag):
            if (slot, tag) != expected:
                raise ValueError("wrong external binding")
            return "units"

        plan = pair.Plan.parse(data, {("combine", None): ("combined", 2)})
        im = generate.Image()
        im.emit("0 TLOAD VALUE OR 68 SIZE LT OR @reject JUMPI 0 LOAD 224 SHR @save JUMPI "
                "@sample JUMP reject: DEST 0 0 REVERT reply: DEST 0 STORE 32 0 RETURN")

        def arm(name):
            im.emit(f"{name}: DEST {name}.body:")
            if name == plan.action:
                im.emit("1 0 TSTORE")

        def continuation(offsets):
            im.emit(f"{offsets[0]} MLOAD 2 SSTORE 0 0 TSTORE STOP")

        plan.emit(arm, im.emit, continuation, lookup=lookup, **options)
        checked.compile_ast(2, ("add", ("arg", 0), ("arg", 1))).emit(im, label="combined")
        im.emit(fixed_calls.Call(*expected, (), "word").read("units", jump="read"))
        im.emit("read: DEST GAS STATICCALL ISZERO @reject JUMPI RETURNDATASIZE 32 XOR @reject JUMPI "
                "0 MLOAD SWAP1 JUMP")
        code = im.link()
        for name, effects in ((plan.query, False), (plan.action, True)):
            graph = lift_graph.lift(code, im.labels[name+".body"], effects=effects,
                                    kernels={im.labels["combined"]: ("combined", 2)})
            trace = graph.lean("Remote.Sequence" if effects else "Remote")
            assert ".invoke" in trace and ".kernel combined" in trace and ".calc .sub" in trace
        return code

    data = infer(SOURCE)
    slot, tag = expected = tuple(data["paths"][0]["steps"][1]["read"])
    assert (slot, data["indexArg"], data["project"], data["disabled"]) == (0, 1, 0, 3)
    original = image_of(data, expected)
    changed = infer(SOURCE.replace("n: uint256, i: int128", "i: int128, n: uint256")
                    .replace("s.peer, s.stock, s.saved, if s.paused then 1 else 0",
                             "if s.paused then 1 else 0, s.stock, s.saved, s.peer")
                    .replace('"units"', '"supply"').replace("index i 2", "index i 3")
                    .replace("else 3", "else 5").replace(")).1", ")).2"))
    slot2, tag2 = tuple(changed["paths"][0]["steps"][1]["read"])
    assert (slot2, changed["indexArg"], changed["project"], changed["disabled"]) == (3, 0, 1, 0)
    assert tag2 != tag and len(changed["paths"]) == 3
    other = image_of(changed, (slot2, tag2))
    assert original != other
    if anvil:
        run_images(original, other)
    rejected(lambda: image_of(changed, expected), "wrong external binding")
    rejected(lambda: image_of(data, expected, scratch=pair.Scratch((128, 128), 256, (160, 192))),
             "overlapping scratch")
    rejected(lambda: infer(SOURCE.replace("let j ← index i 2", "let j ← index i 4")), "different index")
    rejected(lambda: infer(SOURCE.replace("meterPair s n j", "meterPair s (n+1) j")), "different computations")
    rejected(lambda: infer(SOURCE.replace(")).1", ")).1 + 1")), "unmodified projection")
    rejected(lambda: infer(SOURCE.replace("!s.paused", "s.paused")), "negative boolean guard")
    broken = deepcopy(data)
    broken["paths"][1]["steps"][1]["read"][1] ^= 1
    rejected(lambda: image_of(broken, expected), "incompatible indexed operations")
    print("Reinferred storage, argument order, bound, method and projection. Rejected inconsistent merges.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--linked", action="store_true", help="build the endpoint proofs for the linked image")
    cli.add_argument("--anvil", action="store_true", help="also execute both synthetic images on Cancun")
    if not __debug__:
        cli.error("assertions are required")
    args = cli.parse_args()
    integrated(args.linked)
    synthetic(args.anvil)
