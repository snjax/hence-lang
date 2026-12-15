"""Replay LP redemption through both transfers with two different DSL layouts."""
import market_liquidity_pay
import market_proportion as lp
import market_replay as replay
from test_market_more_issue import check, source_claim

MODULE = "FormalEVM.IR.Auto.ServiceRedemption"


def exercise(plan, at, strict):
    parsed = source_claim(plan)
    remove = plan["liquidity"]["burn"]
    return f"""section
open World World.Execution IR.Auto

theorem parsed : {parsed} := by native_decide

theorem liquidityPay : {market_liquidity_pay.claim(at)} where
  logs := liquidityLogs
  shared := ServicePayout.shared (by native_decide) lpPrice.removeQuery.gate
  checked := by native_decide

def Redeemed : Prop :=
  ServiceRedemption.Execution raw code {replay.bounds(remove)} {at['query']} (IR.GatedBucket.rejectPC plan)
    {lp.site(at, False)} {at['removePriced']} {at['refundShares']} {at['perform']} {at['transferGas']} {at['removed']}

theorem redeemed : Redeemed :=
  ServiceRedemption.certify lpPrice removed removeGuard removeOwner removeFunds (by native_decide) liquidityPay

def probe (machine : Bool) (token : EVM.Bytes) (budget : Nat) (warm : Bool)
    (cap : Nat := 6) (units : Nat := 13) (caller : EVM.Bytes := [])
    (ro : Bool := false) (depth : Nat := 0) (cash : Nat := 13) :=
  let j : State :=
    {{ledger := {{state := {{current := fun _ key =>
                  if key == 0 then 400 else if key == 1 then 13 else if key == LP.units 100 then units else 0}},
                balance := fun a => if a = 200 then cash else 5,
                code := fun a => if a = 400 then token else if a = 100 then caller else code}},
     warmSlot := fun _ k => k == LP.units 100 && warm, depth := depth}}
  let data := EVM.write 4 123 ++ EVM.write 32 7 ++ EVM.write 32 cap ++ EVM.write 32 1 ++ EVM.write 32 99
  let p : Process :=
    {{env := ⟨200,200,100,0,data,budget,ro⟩, journal := j, cpu := ⟨{at['acquireRemove']},[13],[]⟩}}
  let out := if machine then eval j p else
    ServiceQuoteResult.readReserve j p 400 {at['query']} {lp.site(at, False)} 13 [] fun b n =>
      if b.cpu.pc != {at['removeReserved']} || b.cpu.stack != [13] || b.cpu.memory.length != 64 ||
          b.env.readOnly || b.journal.ledger.state.transient 200 0 != 1 || EVM.read 32 b.cpu.memory != n
      then none else eval j b
  out.map fun o => (o.exit, o.gasLeft, o.observed, o.pending.ledger.state.transient 200 0,
    o.pending.ledger.state.current 200 1, o.pending.ledger.state.current 200 (LP.units 100),
    o.pending.ledger.balance 200, o.pending.ledger.balance 100, o.pending.ledger.state.logs)

def executionOK : Bool := Id.run do
  -- Return 13 for balanceOf (36 bytes of calldata), and true or false for transfer.
  let yes : EVM.Bytes := [54,96,36,20,96,12,2,96,1,1,95,82,96,32,95,243]
  let fail := (yes.set 5 13).set 8 0
  let logs :=
    [encodeLog 200 ⟨ServiceCompletion.event raw DSL.Exchange.Full.imports "RemoveLiquidity",[100,7,7]⟩,
     encodeLog 200 ⟨ServiceLiquidityLogs.transfer,[100,0,7]⟩]
  let requests := fun (obs : List Observation) =>
    obs.map fun o => (o.frame.codeAt.val,o.frame.readOnly,o.frame.value,o.frame.data)
  let lookup := (400,true,0,World.Execution.Balance.query 200)
  let refund : Nat × Bool × Nat × EVM.Bytes := (100,false,7,[])
  let pay := (400,false,0,(Transfer.Request.transfer 100 7).bytes)
  -- Only the owner's LP slot differs between the two states.
  let some (.reverted [],cold,_,0,13,6,13,5,[]) := probe true yes 100000 false 6 6 | return false
  let some (.reverted [],hot,_,0,13,6,13,5,[]) := probe true yes 100000 true 6 6 | return false
  if hot != cold + 2000 then return false
  return [true,false].all fun warm => Id.run do
    let cases : List EVM.Bytes := [yes,fail,yes.set 13 31,[95,95,253],[0x41]]
    let same := cases.all fun coin =>
      [0,104,122,5000,100000].all fun g =>
        probe true coin g warm == probe false coin g warm
    let some (.returned data,left,success,0,6,6,6,12,ls) := probe true yes 100000 warm | return false
    let some (.reverted [],_,failed,0,13,13,13,5,[]) := probe true fail 100000 warm | return false
    let some (.reverted [],_,refused,0,13,13,13,5,[]) := probe true yes 100000 warm 6 13 [95,95,253]
      | return false
    let some (.reverted [],_,short,0,13,6,13,5,[]) := probe true yes 100000 warm 6 6 | return false
    let some (.exception,0,[],0,13,13,13,5,[]) := probe true yes 100000 warm 6 13 [] true | return false
    let some (.reverted [],_,[],0,13,13,13,5,[]) := probe true yes 100000 warm 6 13 [] false 1024 | return false
    let some (.reverted [],_,overflow,0,13,13,_,5,[]) :=
      probe true yes 100000 warm 6 13 [] false 0 (modulus-1) | return false
    let some (exit,_,calls,_,_,_,_,_,_) := probe true yes 100000 warm 7 | return false
    let cost := 100000 - left
    let some (.exception,0,_,0,13,13,13,5,[]) := probe true yes (cost-1) warm | return false
    let some (.returned _,0,_,0,6,6,6,12,_) := probe true yes cost warm | return false
    return same && data == EVM.write 32 7 ++ EVM.write 32 7 && logs == ls &&
      requests success == [lookup,refund,pay] && requests failed == [lookup,refund,pay] &&
      requests refused == [lookup,refund] && requests short == [lookup] &&
      requests overflow == [lookup] && (probe true [0x41] 100000 warm).isNone &&
      (if {str(strict).lower()} then exit == Exit.reverted [] && requests calls == [lookup]
       else exit == Exit.returned data && requests calls == [lookup,refund,pay])

theorem checkedExecution : executionOK = true := by native_decide
end
end FormalEVM.Candidate
namespace FormalEVM.Request
open Candidate Market.Liquidity.Replay
theorem delivered : {parsed} ∧ Redeemed ∧ executionOK = true := ⟨parsed,redeemed,checkedExecution⟩
end FormalEVM.Request
"""


def main():
    replay.lake_build.build(MODULE, replay.MODULE, replay.ROUTER, replay.BOOT)
    base = replay.DEFAULT.read_text()
    changed = (base.replace("addLiquidity", "contribute").replace("removeLiquidity", "redeem")
                   .replace("event RemoveLiquidity(indexed address, indexed Nat, indexed Nat)",
                            "event RemoveLiquidity(address, Nat, Nat)")
                   .replace("eth >= minEth && tokens", "eth > minEth && eth >= minEth && tokens"))
    assert "event RemoveLiquidity(address, Nat, Nat)" in changed and "eth > minEth" in changed
    sites = set()
    for source, plan in zip((base, changed), replay.market.trade_plans([base, changed]), strict=True):
        code, at, _ = replay.market.link_runtime(plan)
        sites.add(at["refundShares"])
        check(source, plan, code, at, source == changed, module=MODULE, case=exercise,
              row="burn", side="remove", extra="liquidityPay")
    assert len(sites) == 2
    print("Verified proportional redemption on two DSL layouts, including owner load, sends, rollback, logs and gas")


if __name__ == "__main__":
    main()
