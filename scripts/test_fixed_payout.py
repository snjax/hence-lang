"""Reproduce a deployed payout path and vary the action, ABI, state layout and event."""
import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend import checked, fixed, fixed_payout, generate, lift, lift_remote, three_pool

# Two reserves, non-contiguous storage in a different order, shares last,
# target 1 before target 0, both multiplication orders and no log padding.
EXAMPLE = """
open FormalEVM DSL.Fixed DSL.ThreePool
open scoped DSL.Fixed
def slots (s : Pool) :=
  [s.coins.x,s.coins.y,s.coins.z,s.balances.y,s.balances.z,s.balances.x,
   s.fee,s.adminFee,s.owner,s.token]
def paid : Event := ⟨"Paid",[(.scalar .address,true),(.vector .uint 2,false),(.scalar .uint,false)]⟩
def exits : List (Endpoint Pool) := api (s,msg) {
  external exitPool(limits: uint256[2], amount: uint256) => do
    let total ← s.supply
    let first ← Math.mulDiv amount s.balances.y total
    insist (first ≥ limits[0]) "Too low"
    require (first ≤ s.balances.y)
    s.pay msg 1 first
    let second ← Math.mulDiv s.balances.x amount total
    insist (second ≥ limits[1]) "Too low"
    require (second ≤ s.balances.x)
    s.pay msg 0 second
    let y ← DSL.Checked.sub s.balances.y first
    let x ← DSL.Checked.sub s.balances.x second
    s.redeem msg amount
    let remaining ← DSL.Checked.sub total amount
    emit {s with balances := ⟨x,y,s.balances.z⟩} paid [msg.sender,first,second,remaining]
}
#eval IR.Auto.Payout.exportPlan (infer_payout exits selecting [0] using slots)
"""


def proposals():
    source = fixed_payout.driver("FormalEVM.ThreePool.Storage")
    changes = [
        ("first ≥ limits[0]", "first ≥ limits[1]"),
        ("second ≤ s.balances.x", "second ≤ s.balances.z"),
        ("0 second", "0 first"),
        ("pay msg 0 second", "pay msg 1 second"),
        ("s.balances.x amount total", "s.balances.x amount first"),
        ("redeem msg amount", "redeem msg first"),
        ("⟨x,y,s.balances.z⟩", "⟨y,x,s.balances.z⟩"),
        ("msg.sender,first,second", "msg.sender,second,first"),
    ]
    for i, (old, new) in enumerate([("", ""), *changes]):
        assert not old or EXAMPLE.count(old) == 1
        source += f"namespace Test{i}\n" + EXAMPLE.replace(old, new) + f"end Test{i}\n"
    return list(map(json.loads, fixed._lake("env", "lean", "--stdin", source=source).splitlines()))


def variant(helpers, linked):
    good, *others = proposals()
    plan = fixed_payout.Payout.parse(good, helpers)
    assert plan.shares == 2 and plan.name == "exitPool" and plan.words == 3
    assert plan.assets == (fixed_payout.Asset(1, 3, 0, True), fixed_payout.Asset(0, 5, 1, False))
    assert plan.reason == "Too low"
    for steps, post in others:
        try:
            fixed_payout.Payout.parse((steps, post), helpers)
        except ValueError:
            continue
        raise AssertionError("accepted an incompatible payout action")

    img = generate.Image()
    img.emit("STOP reject: DEST 0 0 REVERT done: DEST 0 0 TSTORE STOP " + "STOP " * 256)

    def emit(text):
        img.emit(checked.checked(text, "reject"))

    helpers.emit(emit, reject="@reject JUMPI", call=three_pool.call, query="query", pay="pay",
                 pull="pull", collect="collect", shared="lp")
    plan.emit(lambda name: emit(f"{name}: 1 0 TSTORE"), emit, call=three_pool.call, pay="pay",
              supply=128, offset=192, done="@done JUMP", site="two")
    why = plan.reason.encode()
    emit(f"twoSlip: DEST 0x08c379a0 0 STORE 32 32 STORE {len(why)} 64 STORE "
         f"0x{why.ljust(32, bytes(1)).hex()} 96 STORE 100 28 REVERT")
    code = img.link()
    start = img.labels[plan.name]
    trace = lift_remote.trace(code, start, effects=True, mixed=True, arithmetic=True)
    assert trace.count(".invoke") == 1 and trace.count(".move") == 3
    assert trace.count(".log 2") == 1 and trace.count(".reason") == 2
    if linked:
        fixed._lake("build", "FormalEVM.IR.Auto.Remote.Sequence.Replay")
        first = start + len(lift.ACQUIRE)
        source = f"""
import FormalEVM.IR.Auto.Remote.Sequence.Replay
import FormalEVM.ThreePool.Storage
{EXAMPLE.split('#eval')[0]}
open EVM IR.Auto IR.Auto.FrameProof
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000
def rt : Bytes := {list(code)}
def body : Remote.Sequence.Trace := {trace}
#guard body.check rt (jumpdests rt) {first}
#guard !(body.check (rt.set {first} 0) (jumpdests rt) {first})
def widths (s : Pool) := s.coins.x < 2^160 ∧ s.coins.y < 2^160 ∧
    s.coins.z < 2^160 ∧ s.token < 2^160 ∧ s.balances.Fits
example : obligations (Remote.Sequence.Semantics (Eventful.Ready widths slots) slots)
    exits [body] := by
  replay_sequence_math [body,slots,widths,Math.Triple.Fits,Math.Triple.get,Pool.supply,
    Pool.redeem,Pool.pay,Assets.read,Assets.totalSupply,Assets.redeem,Assets.move,
    Assets.transfer,emit,Math.mulDiv,DSL.Fixed.insist] model [paid]
"""
        fixed._lake("env", "lean", "--trust=0", "--stdin", source=source)


def current(helpers):
    plan = fixed_payout.load("FormalEVM.ThreePool.Storage", "FormalEVM.DSL.ThreePool.methods",
                             7, "FormalEVM.ThreePool.storage", helpers)
    methods, events = three_pool.catalogue()
    assert methods[plan.name] == (plan.selector, 4, False)
    assert plan.topic == events["RemoveLiquidity"] and plan.words == 7
    code, labels, _ = three_pool.runtime()
    start = labels[plan.name + ".body"]
    img = generate.Image()
    img.emit("STOP " * start)

    tokens = []

    def emit(text):
        tokens.extend(checked.checked(text, "reject").split())

    plan.emit(lambda _: emit("1 0 TSTORE"), emit, call=three_pool.call, pay="pay",
              supply=160, offset=608, done="@done JUMP", site="pro")
    # Resolve local returns afresh, using linked PCs for the external helpers.
    local = {t[:-1] for t in tokens if t.endswith(":")}
    img.emit(" ".join(str(labels[t[1:]]) if t.startswith("@") and t[1:] not in local else t
                      for t in tokens))
    assert img.link()[start:] == code[start:labels["add_liquidity"]]
    b = plan.reason.encode()
    assert all(generate.push(int.from_bytes(b[k:k+32].ljust(32, bytes(1)), "big"))
               in code[labels["proSlip"]:] for k in range(0, len(b), 32))
    hints = lift_remote.module("FormalEVM.ThreePool", code, {"removeBody": (start, True)},
                               mixed=True, arithmetic=True)
    assert hints == (ROOT / "FormalEVM/ThreePool/RemoveHints.lean").read_text()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="also check the variant in Lean")
    args = parser.parse_args()
    group = three_pool.external()
    current(group)
    variant(group, args.linked)
    print("Fixed payouts: exact three-asset bytes and trace, two-asset variant, eight incompatible edits rejected")
