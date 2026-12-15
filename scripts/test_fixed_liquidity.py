"""Compile two independent sets of fee, guard and share formulas for a two-asset pool."""
import argparse
from copy import deepcopy
import json

from test_fixed_mixed_queries import rejected
from test_fixed_product_plan import SOURCE
from backend import checked, fixed, fixed_product as fp, fixed_liquidity as fl, fixed_deposit, generate

MODEL = SOURCE.split("#eval")[0] + """
structure Claim where
  balances : Pair
  fees : Pair
  price : Nat
  shares : Nat

def value (p : Pair) (w : Nat) := combine p.x p.y w

def issue (before now : Pair) (w rate admin supply original : Nat) : Option Claim := do
  let updated ← value now w
  guard (original < updated)
  if supply = 0 then return ⟨now, ⟨0,0⟩, updated, updated⟩
  let net ← change before now w rate admin original updated
  let shares ← div (← mul (← sub net.invariant original) supply) original
  return ⟨net.reserves, net.fees, updated, shares⟩

def redeem (before withdrawn : Pair) (w fee admin supply : Nat) : Option Claim := do
  guard (supply ≠ 0)
  let rate ← div (← mul fee 2) 5
  let now : Pair := ⟨← sub before.x withdrawn.x, ← sub before.y withdrawn.y⟩
  let original ← value before w
  let updated ← value now w
  let net ← change before now w rate admin original updated
  let shares ← div (← mul (← sub original net.invariant) supply) original
  guard (shares ≠ 0)
  return ⟨net.reserves, net.fees, updated, ← add shares 2⟩

def runCase (args : List Nat) : Option (List Nat) := do
  let [burn,x,y,supply] := args | none
  let old := Pair.mk 100 200
  let balance := Pair.mk x y
  let claim ← if burn = 0 then
      issue old balance 10 50 40 supply (if supply = 0 then 0 else 310)
    else redeem old balance 10 50 40 supply
  return [claim.shares,claim.balances.x,claim.balances.y,claim.price,claim.fees.x,claim.fees.y]

#eval IO.println (Lean.toJson (infer_product value kernels [combine],
  infer_products issue kernels [change,value],
  infer_products redeem kernels [change,value],
  infer_product change kernels [combine], (cases : List (List Nat)).map runCase)).compress
"""
SCRATCH = fixed_deposit.Scratch(128,160,192,224,256,288,320,384,448,512)


CASES = [[0,110,220,0], [0,100,200,310], [0,100,180,310], [0,200,220,310],
         [1,0,0,310], [1,1000,0,310], [1,10,50,0], [1,10,50,310],
         [1,0,200,310], [0,200,300,2**256-1], [0,0,0,0], [1,10,50,1]]
CASES += [[mode, x, y, 311] for mode in (0,1) for x in (1, 99, 100, 101)
          for y in (2, 199, 200, 201)]


def extract(source):
    source = source.replace("(cases :", f"({CASES} :")
    raw, (up, (down, (settle, results))) = json.loads(fixed._lake("env", "lean", "--stdin", source=source))
    return (raw, up, down, settle), results


def image(raw, up, down, settle):
    s = SCRATCH
    plan = fl.Liquidity.parse(raw, up, down, normalize="value", price="combine", settle="change")
    kernel = fp.Product.parse(settle, {("combine", None): ("getD", 3)})
    im = generate.Image()

    def emit(code):
        im.emit(checked.checked(code, "fail"))

    # Two ABI amounts, branch, weight, supply, rate/fee, admin, and both old reserves.
    emit("68 LOAD 128 STORE 100 LOAD 160 STORE 132 LOAD DUP1 192 STORE 7 SSTORE 164 LOAD 8 SSTORE "
         "196 LOAD DUP1 320 STORE 1 SSTORE 228 LOAD DUP1 352 STORE 3 SSTORE")
    emit("0 LOAD 224 SHR @burn JUMPI 4 LOAD 384 STORE 36 LOAD 416 STORE 160 MLOAD ISZERO @fresh JUMPI")
    emit(plan.invariant("original", ["320 MLOAD","352 MLOAD"], "128 MLOAD"))
    emit("224 STORE fresh: DEST")
    options = dict(scratch=s, reserves=(1,3), admin=8, reject="@fail JUMPI")
    emit(plan.mint(**options))
    emit("@reply JUMP burn: DEST")
    emit(plan.burn(**options, amounts=(0,1), fee=7))
    emit("reply: DEST 0 STORE 1 SLOAD 32 STORE 3 SLOAD 64 STORE 256 MLOAD 96 STORE "
         "448 MLOAD 128 STORE 480 MLOAD 160 STORE 192 0 RETURN fail: DEST 0 0 REVERT settle: DEST")
    fp.settle(kernel, emit, before=s.old, updated=s.incoming, output=(1,3), fees=s.fees,
              amp="128 MLOAD", rate="192 MLOAD", admin="8 SLOAD", initial="224 MLOAD", final="256 MLOAD")
    checked.compile_ast(3, ("add", ("add", ("arg", 0), ("arg", 1)), ("arg", 2))).emit(
        im, label="getD", reject="fail")
    return im.link()


def controls(data):
    raw, up, down, settle = deepcopy(data)
    up[0]["steps"][-1]["test"][1][0] = False
    rejected(lambda: image(raw, up, down, settle), "bootstrap")
    raw, up, down, settle = deepcopy(data)
    down[0]["results"][1] = down[0]["results"][0]
    rejected(lambda: image(raw, up, down, settle), "tuple")
    raw, up, down, settle = deepcopy(data)
    fields = [step["field"] for step in down[0]["steps"] if "field" in step]
    fields[-1][1] = 1
    rejected(lambda: image(raw, up, down, settle), "projection")
    raw, up, down, settle = deepcopy(data)
    down[0]["steps"][-2]["test"][0][1] = ["lit", 0]
    rejected(lambda: image(raw, up, down, settle), "nonzero check")
    raw, up, down, settle = deepcopy(data)
    up[1]["steps"][0]["call"]["args"].reverse()
    rejected(lambda: image(raw, up, down, settle), "bootstrap")


def exercise(variants):
    from allowance_fixture import chain, create, encode
    with chain.anvil() as rpc:
        sender = rpc.call("eth_accounts")[0]
        for variant, (code, results) in enumerate(variants):
            init = b"\x61" + len(code).to_bytes(2, "big") + bytes.fromhex("80600a5f395ff3") + code
            dest = create(rpc, sender, code, init)

            def run(burn, x, y, supply, result=None):
                # A four-byte selector precedes the two uints in this harness.
                payload = encode([x,y,10,supply,50,40,100,200])
                data = "0x" + (b"\x00\x00\x00"+bytes([burn])).hex() + payload
                observed = rpc.query({"from": sender, "to": dest, "data": data})
                expected = (False,"0x") if result is None else (True, "0x"+encode(result))
                assert observed == expected, (variant, burn, x, y, supply, observed, expected)

            for case, expected in zip(CASES, results, strict=True):
                run(*case, expected)
    print(f"Compared {len(CASES)*len(variants)} Anvil results with Lean, including bootstrap and rounding")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--anvil", action="store_true")
    args = parser.parse_args()
    fixed._lake("build", fp.INFERENCE)
    data, expected = extract(MODEL)
    variant, alternative = extract(MODEL.replace("original < updated", "original ≤ updated")
                     .replace("add shares 2", "add shares 5"))
    variants = image(*data), image(*variant)
    assert variants[0] != variants[1]
    assert expected[1] is None and alternative[1][0] == 0
    assert expected[7][0] == 66 and alternative[7][0] == 69
    controls(data)
    if args.anvil:
        exercise(list(zip(variants, (expected, alternative))))
    print("Lowered the guarded products with different arity and rejected five invalid plans")


if __name__ == "__main__":
    main()
