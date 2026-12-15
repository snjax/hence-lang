"""Exercise a two-lane variation of the inferred settlement arithmetic."""
import argparse
from dataclasses import replace
import json

from test_fixed_mixed_queries import ROOT, rejected
from backend import fixed, fixed_product as fp, generate, checked, three_pool


SOURCE = """
import FormalEVM.IR.Auto.InferProduct
open FormalEVM DSL.Checked IR.Auto

structure Pair where
  x : Nat
  y : Nat

structure Change where
  reserves : Pair
  fees : Pair
  invariant : Nat

def combine (x y w : Nat) : Option Nat := do add (← add x y) w

def change (prior changed : Pair) (weight rate admin d0 d1 : Nat) : Option Change := do
  let a ← div (← mul d1 prior.x) d0
  let b ← div (← mul d1 prior.y) d0
  let f ← div (← mul (max a changed.x - min a changed.x) rate) 100
  let g ← div (← mul (max b changed.y - min b changed.y) rate) 100
  let u ← div (← mul f admin) 100
  let v ← div (← mul g admin) 100
  let rx ← sub changed.x u
  let ry ← sub changed.y v
  let p ← sub changed.x f
  let q ← sub changed.y g
  let result ← combine p q weight
  return ⟨⟨rx,ry⟩,⟨f,g⟩,result⟩

#eval IO.println (Lean.toJson (infer_product change kernels [combine])).compress
"""


def load(source):
    raw = fixed._lake("env", "lean", "--stdin", source=source)
    return fp.Product.parse(json.loads(raw), {("combine", None): ("combined", 3)})


def image(plan, **options):
    im = generate.Image()
    im.emit("0 LOAD 128 STORE 32 LOAD 160 STORE 64 LOAD 192 STORE 96 LOAD 224 STORE "
            "@reply @start JUMP reject: DEST 0 0 REVERT reply: DEST 0 STORE 1 SLOAD 32 STORE "
            "3 SLOAD 64 STORE 256 MLOAD 96 STORE 288 MLOAD 128 STORE 160 0 RETURN start: DEST")
    bindings = dict(before=128, updated=192, output=(1, 3), fees=256, amp="128 LOAD",
                    rate="160 LOAD", admin="192 LOAD", initial="224 LOAD", final="256 LOAD")
    fp.settle(plan, lambda s: im.emit(checked.checked(s, "reject")), **(bindings | options))
    checked.compile_ast(3, ("add", ("add", ("arg", 0), ("arg", 1)), ("arg", 2))).emit(im, label="combined")
    return im.link()


def exercise(variants):
    from allowance_fixture import chain, create, encode
    with chain.anvil() as rpc:
        sender = rpc.call("eth_accounts")[0]
        for denominator, code in variants:
            size = len(code).to_bytes(2, "big")
            init = b"\x61" + size + bytes.fromhex("80600a5f395ff3") + code
            dest = create(rpc, sender, code, init)

            def run(values, expected=None):
                result = rpc.query({"from": sender, "to": dest, "data": "0x" + encode(values)})
                correct = (False, "0x") if expected is None else (True, "0x" + encode(expected))
                assert result == correct, (values, result, correct)

            for x, y in [(110, 310), (200, 160), (150, 240)]:
                a, b = abs(150-x)*25//denominator, abs(240-y)*25//denominator
                run([100, 160, x, y, 11, 25, 40, 2, 3],
                    [x-a+y-b+11, x-a*40//denominator, y-b*40//denominator, a, b])
            for d0, d1 in [(0, 3), (2, 2**256-1)]:
                run([100, 160, 110, 310, 11, 25, 40, d0, d1])
            run([100, 160, 1, 310, 11, 25, 40, 2, 3])
            run([100, 160, 110, 310, 2**256-1, 25, 40, 2, 3])
    print("Both fee schedules executed on Anvil, including zero distance, both signs and failures")


def main():
    cli = argparse.ArgumentParser()
    cli.add_argument("--linked", action="store_true")
    cli.add_argument("--anvil", action="store_true")
    args = cli.parse_args()
    fixed._lake("build", fp.INFERENCE)
    plan = load(SOURCE)
    assert plan.sizes == (2, 2, 1, 1, 1, 1, 1) and len(plan.results) == 5
    variants = [(100, image(plan)), (50, image(load(SOURCE.replace(") 100", ") 50"))))]
    assert variants[0][1] != variants[1][1]
    rejected(lambda: image(plan, admin="1 SLOAD"), "aliases a reserve")
    rejected(lambda: image(plan, initial="120 MLOAD"), "aliases product scratch")
    rejected(lambda: image(plan, fees=192), "overlapping")
    rejected(lambda: image(plan, output=(1, 1)), "duplicate")
    rejected(lambda: image(replace(plan, sizes=(1,) + plan.sizes[1:])), "shape")
    extra = ("div", ("arg", 0), ("lit", 0))
    rejected(lambda: image(replace(plan, steps=plan.steps+(extra,))), "dropped")
    changed = replace(plan, results=plan.results[:2]+plan.results[3:4]+plan.results[2:3]+plan.results[-1:])
    rejected(lambda: image(changed), "lane-local")
    if args.anvil:
        exercise(variants)
    if args.linked:
        original = three_pool.settlement()
        assert original.sizes == (3, 3, 1, 1, 1, 1, 1) and len(original.results) == 7
        code, labels, _ = three_pool.runtime()
        anchor = min(labels[k] for k in ("getD", "solveY", "ramp"))
        assert three_pool.regions.image(code, anchor) in (ROOT / "FormalEVM/ThreePool/Code.lean").read_text()
        fixed._lake("build", "FormalEVM.ThreePool.Deposit", "FormalEVM.ThreePool.Imbalance")
    print("Inferred nested product results and refused lost operations and inconsistent layouts")


if __name__ == "__main__":
    main()
