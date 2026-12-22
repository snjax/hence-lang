"""Infer both sides of a linked change in reserves, including guarded payments."""
import argparse
import json

from test_fixed_mixed_queries import ROOT, rejected
from backend import fixed, fixed_deposit, fixed_imbalance, lift_graph, three_pool

MODULE = "Hence.ThreePool.Storage"
METHODS = "Hence.DSL.ThreePool.methods"
STORAGE = "Hence.ThreePool.storage"
MATH = "Hence.DSL.ThreePool.Math."
SCRATCH = fixed_deposit.Scratch(128, 160, 192, 224, 256, 288, 320, 416, 512, 608)


def integrated(helpers, amp, linked):
    plan = fixed_imbalance.load(MODULE, METHODS, 8, STORAGE, helpers, amp,
                                kernels=(MATH+"ramp", MATH+"burn"))
    deposit = fixed_deposit.load(MODULE, METHODS, 3, STORAGE, helpers, amp,
                                 kernels=(MATH+"ramp", MATH+"getD_mem", MATH+"mint"))
    assert plan.reason == deposit.reason and plan.fee == deposit.fee
    assert plan == three_pool.imbalance() and deposit == three_pool.deposit()
    assert plan.reserves == (3, 4, 5) and plan.amounts == (0, 1, 2)
    assert plan.fee == 6 and plan.admin == 7
    methods, events = three_pool.catalogue()
    assert methods[plan.name] == (plan.selector, 4, False)
    assert plan.topic == events["RemoveLiquidityImbalance"]
    code, labels, _ = three_pool.runtime()
    anchor = min(labels[k] for k in ("ramp", "getD", "solveY"))
    assert three_pool.regions.image(code, anchor) in (ROOT / "Hence/ThreePool/Code.lean").read_text()
    targets = {labels["ramp"]: ("amplifier", 5), labels["getD"]: ("invariantD", 4)}
    trace = lift_graph.lift(code, labels[plan.name+".body"], kernels=targets, effects=True).lean("Remote.Sequence")
    assert trace in (ROOT / "Hence/ThreePool/ImbalanceHints.lean").read_text()
    if linked:
        fixed._lake("build", "Hence.ThreePool.Imbalance")
    print(f"Matched {len(code)} linked bytes, labels, dispatch mode and full withdrawal trace")


SOURCE = """
open Hence DSL.Fixed DSL.ThreePool DSL.ThreePool.Math
open scoped DSL.Fixed
def expectedImbalance : Event := ⟨"RemoveLiquidityImbalance",[(.scalar .address,true),(.vector .uint 3,false),(.vector .uint 3,false),(.scalar .uint,false),(.scalar .uint,false)]⟩
def entries : List (Endpoint Pool) := api (s,msg) {
  external cancel(raw: uint256[3], cap: uint256) => do
    require (!s.killed)
    let v := triple raw
    let amounts : Triple := ⟨v.y, v.x, v.z⟩
    let supply ← s.supply
    let net ← burn s.balances amounts (← s.amp msg.time) s.fee s.adminFee supply
    insist (net.shares ≤ cap) "too much"
    s.redeem msg net.shares
    allCoins fun i => do
      if amounts.get i ≠ 0 then s.pay msg i (amounts.get i)
    let total ← sub supply net.shares
    emit {s with balances := net.reserves} expectedImbalance
      ([msg.sender] ++ words v ++ words net.fees ++ [net.invariant,total])
}
def plan := infer_imbalance entries selecting [0] using ThreePool.storage with_kernels Math.ramp, Math.burn
#eval IR.Auto.Imbalance.exportPlan plan
"""


def variant(helpers, amp):
    def infer(source):
        text = fixed_imbalance.driver(MODULE) + source
        data = json.loads(fixed._lake("env", "lean", "--stdin", source=text))
        return fixed_imbalance.Imbalance.parse(data, helpers, amp)

    plan = infer(SOURCE)
    assert plan.name == "cancel" and plan.reason == "too much" and plan.amounts == (1, 0, 2)
    lines = []

    def burn(**inputs):
        assert inputs["amounts"] == (1, 0, 2)
        return "kernel"

    def emit(settlement):
        plan.emit(lines.append, lines.append, call=three_pool.call, scratch=SCRATCH,
                  settlement=settlement, reject=three_pool.BAD, burn=burn)

    emit((3, 7))
    for i, off in enumerate((36, 4, 68)):
        site, arg = f"burnPay{i}", f"{off} LOAD"
        assert f"{arg} ISZERO @{site} JUMPI " + three_pool.call("pay", site, str(i), arg) in lines
    rejected(lambda: emit((3, 6)), "settlement layout")
    for old, new, reason in [
        ("amounts.get i ≠ 0", "amounts.get 0 ≠ 0", "expected a payment guarded"),
        ("then s.pay msg i (amounts.get i)", "then s.pay msg i (amounts.get i) else s.pay msg i 1",
         "expected a payment guarded"),
        ("s.pay msg i", "s.pay msg 0", "conditional asset payment"),
        ("s.pay msg i (amounts.get i)", "s.pay msg i (amounts.get 0)", "payment amount"),
        ("net.shares ≤ cap", "cap ≤ net.shares", "upper bound"),
        ("sub supply net.shares", "sub net.shares supply", "supply debit"),
        ("balances := net.reserves", "balances := net.fees", "reserve writes"),
        ("words v ++", "words amounts ++", "raw amounts"),
    ]:
        assert old in SOURCE
        rejected(lambda: infer(SOURCE.replace(old, new)), reason)
    print("Recompiled permuted amounts and rejected mismatched guards, calls, limit, debit, event and layout")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true")
    args = parser.parse_args()
    helpers, amp = three_pool.external(), three_pool.amplification()
    integrated(helpers, amp, args.linked)
    variant(helpers, amp)
