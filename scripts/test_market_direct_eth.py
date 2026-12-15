"""Replay complete ETH settlements on both an original and a relocated DSL."""
import subprocess
from unittest.mock import patch

import auto_trust
import market_completion
import market_direct_eth as direct
import market_pay_eth
import market_payout
import market_price_inputs
import market_price_limits
import market_quotes
import market_replay as replay
import market_reserve
import test_market_pay_eth


def exercises(labels):
    return f"""section
open World World.Execution

def probe (machine : Bool) (recipient asset : EVM.Bytes) (budget : Nat) :=
  let j : State :=
    {{ledger := {{state := {{current := fun _ _ => 400}},
                balance := fun a => if a = 200 then 100 else 0,
                code := fun a => if a = 400 then asset else if a = 300 then recipient else code}}
     warm := fun _ => true, warmSlot := fun _ _ => true}}
  let p : Process :=
    {{env := ⟨200,200,100,0,[],budget,false⟩,
     journal := writeTransient j 200 0 1,
     cpu := ⟨{labels['payEth']},[77,9,77,300],List.replicate 64 0⟩}}
  let out := if machine then eval j p else
    IR.Auto.ServiceDirectEth.outcome raw DSL.Exchange.Full.imports code
      {labels['perform']} {labels['transferGas']} {labels['sendEth']} {labels['collect']} {labels['ethPaid']}
      77 9 77 j 400 300 p
  out.map fun o => (o.exit, o.gasLeft, o.observed, o.pending.ledger.state.transient 200 0,
    o.pending.ledger.balance 300, o.pending.ledger.state.logs)

def executionOK : Bool :=
  let yes : EVM.Bytes := [96,1,95,82,96,32,95,243]
  let nope : EVM.Bytes := [95,95,253]
  let cases : List (EVM.Bytes × EVM.Bytes) :=
    [([0],yes), ([0],yes.set 1 0), ([0],yes.set 5 31), ([0],nope), (nope,[0x41]),
     ([0],[0x41]), ([0x41],yes)]
  let same := cases.all fun (dst,token) =>
    [0,16,17,9116,9117,100000].all fun g =>
      (probe true dst token g == probe false dst token g)
  let order := fun (obs : List Observation) => obs.map (fun o => o.frame.codeAt.val)
  same && (match probe true [0] yes 100000, probe true [0] (yes.set 1 0) 100000,
      probe true nope [0x41] 100000, probe true [0] [0x41] 100000 with
    | some (.returned data,left,success,0,9,[_]), some (.reverted [],_,failed,0,0,[]),
      some (.reverted [],_,refused,0,0,[]), none =>
        -- The value call needs the full warm fee before the unused stipend comes back.
        let cost := max (17 + 100 + 9000) (100000 - left)
        data == EVM.write 32 77 && order success == [300,400] && order failed == [300,400] &&
        order refused == [300] &&
        [cost-1,cost].all (fun g => (probe true [0] yes g == probe false [0] yes g)) &&
        (match probe true [0] yes (cost-1), probe true [0] yes cost with
        | some (.exception,0,_,0,0,[]), some (.returned _,gas,_,0,9,[_]) => gas == cost + left - 100000
        | _,_ => false)
    | _,_,_,_ => false)

theorem checkedExecution : executionOK = true := by native_decide
end
"""


def check(source, plan, code, labels):
    parts = [f"import {direct.MODULE}", replay.prelude(source, plan, code, labels),
             replay.admission(plan, labels), replay.decoding(plan, code, labels)]
    parts.extend(module.generate(plan, code, labels)
                 for module in (market_quotes, market_reserve, market_price_inputs, market_price_limits,
                                market_payout, market_pay_eth, market_completion, direct))
    parts.extend([test_market_pay_eth.controls(code, labels), exercises(labels)])
    parts.append(f"""end FormalEVM.Candidate
namespace FormalEVM.Request
open Candidate
theorem delivered : {direct.claim(labels)} ∧ rejectsAltered = true ∧ executionOK = true :=
  ⟨directEth, controls, checkedExecution⟩
end FormalEVM.Request
""")
    text = auto_trust.instrument("\n".join(parts), "native", ("Candidate",))[0]
    try:
        report = replay.audit(replay.check(text))
    except subprocess.CalledProcessError as err:
        raise AssertionError(err.stdout + err.stderr) from err
    native = {item["name"].split(".")[2] for item in report["additional"]}
    assert {"payEth", "controls", "payout", "priceLimits", "priceInputs", "reserves",
            "prices", "dispatch", "decoding", "completion", "checkedExecution"} <= native


def main():
    replay.lake_build.build(direct.MODULE, replay.MODULE, replay.ROUTER, replay.BOOT)
    source = replay.DEFAULT.read_text()
    changed = source.replace("tokenToEthSwapOutput", "exitExactly").replace(
        "event EthPurchase(indexed address, indexed Nat, indexed Nat)",
        "event EthPurchase(address, Nat, Nat)")
    base, variant = replay.market.trade_plans([source, changed])
    original, at, _ = replay.market.link_runtime(base)
    make_base = replay.market.exchange.base

    def shifted(emit, *args, **kwargs):
        emit("0 0 0")
        make_base(emit, *args, **kwargs)

    with patch.object(replay.market.exchange, "base", shifted):
        code, labels, _ = replay.market.link_runtime(variant)
    assert "exitExactly" in labels and "event EthPurchase(address, Nat, Nat)" in changed
    assert all(labels[key] != at[key] for key in
               ("payEth", "sendEth", "collect", "perform", "transferGas", "ethPaid", "done", "reply"))
    check(source, base, original, at)
    check(changed, variant, code, labels)
    print("Direct ETH settlements passed in two layouts, including child order, rollback and receipt gas")


if __name__ == "__main__":
    main()
