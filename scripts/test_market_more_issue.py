"""Replay noninitial LP issuance and exercise the complete path on two DSL images."""
import json
import subprocess

import market_liquidity_logs
import market_proportion as lp
import market_quotes
import market_replay as replay

MODULE = "FormalEVM.IR.Auto.ServiceMoreIssue"


def source_claim(plan):
    add, remove = (plan["liquidity"][key] for key in ("issue", "burn"))
    return (f"Source raw {replay.bounds(add)} {replay.bounds(remove)} "
            f"{json.dumps(add['name'])} {json.dumps(remove['name'])} = true")


def exercise(plan, at, strict):
    add = plan["liquidity"]["issue"]
    parsed = source_claim(plan)
    return f"""section
open World World.Execution IR.Auto

theorem parsed : {parsed} := by native_decide

theorem charge : ServiceCharge.Certificate code (IR.GatedBucket.rejectPC plan)
    {at['collect']} {at['perform']} {at['transferGas']} where
  collector := by native_decide
  shared := ServicePayout.shared (by native_decide) lpPrice.addQuery.gate

def Issued : Prop :=
  ServiceMoreIssue.Execution raw code {replay.bounds(add)} {at['query']} (IR.GatedBucket.rejectPC plan)
    {lp.site(at, True)} {at['addPriced']} {at['collect']} {at['issued']} {at['perform']} {at['transferGas']}

theorem issued : Issued :=
  ServiceMoreIssue.certify lpPrice added addGuard addFits charge liquidityLogs

def probe (machine : Bool) (token : EVM.Bytes) (budget : Nat) (warm : Bool)
    (cap : Nat := 2) (ro : Bool := false) (depth : Nat := 0) (cash : Nat := 20) (shares : Nat := 13) :=
  let j : State :=
    {{ledger := {{state := {{current := fun _ key =>
                  if key == 0 then 400 else if key == 1 || key == LP.units 100 then shares else 0}},
                balance := fun _ => cash,
                code := fun a => if a = 400 then token else code}},
     warm := fun _ => warm, warmSlot := fun _ _ => warm, depth := depth}}
  let data := EVM.write 4 123 ++ EVM.write 32 7 ++ EVM.write 32 cap
  let p : Process :=
    {{env := ⟨200,200,100,7,data,budget,ro⟩, journal := j, cpu := ⟨{at['acquireAdd']},[shares],[]⟩}}
  let out := if machine then eval j p else
    ServiceQuoteResult.readReserve j p 400 {at['query']} {lp.site(at, True)} shares [] fun b n =>
      if b.cpu.pc != {at['addReserved']} || b.cpu.stack != [shares] || b.cpu.memory.length != 64 ||
          b.env.readOnly || b.journal.ledger.state.transient 200 0 != 1 || EVM.read 32 b.cpu.memory != n
      then none else eval j b
  out.map fun o => (o.exit, o.gasLeft, o.observed, o.pending.ledger.state.transient 200 0,
    o.pending.ledger.state.current 200 1, o.pending.ledger.state.current 200 (LP.units 100),
    o.pending.ledger.state.logs)

def executionOK : Bool :=
  -- At 13 shares, 13 prior ETH, 1 token and 7 incoming ETH, expect 7 minted shares and 1 token due.
  let yes : EVM.Bytes := [96,1,95,82,96,32,95,243]
  -- Return true to balanceOf (36 bytes of calldata), false to transferFrom.
  let fail : EVM.Bytes := [54,96,36,20,95,82,96,32,95,243]
  let logs :=
    [encodeLog 200 ⟨ServiceCompletion.event raw DSL.Exchange.Full.imports "AddLiquidity",[100,7,1]⟩,
     encodeLog 200 ⟨ServiceLiquidityLogs.transfer,[0,100,7]⟩]
  let requests := fun (obs : List Observation) =>
    obs.map fun o => (o.frame.codeAt.val,o.frame.readOnly,o.frame.data)
  let lookup := (400,true,World.Execution.Balance.query 200)
  let collect := (400,false,(Transfer.Request.transferFrom 100 200 1).bytes)
  [true,false].all fun warm => Id.run do
    let cases : List EVM.Bytes := [yes,fail,yes.set 5 31,[95,95,253],[0x41]]
    let same := cases.all fun coin =>
      [0,104,122,5000,100000].all fun g =>
        probe true coin g warm == probe false coin g warm
    let some (.returned data,left,success,0,20,20,ls) := probe true yes 100000 warm | return false
    let some (.reverted [],_,failed,0,13,13,[]) := probe true fail 100000 warm | return false
    let some (.reverted [],_,refused,0,13,13,[]) := probe true yes 100000 warm 2 false 0 7 | return false
    let some (.exception,0,[],0,13,13,[]) := probe true yes 100000 warm 2 true | return false
    let some (.reverted [],_,[],0,13,13,[]) := probe true yes 100000 warm 2 false 1024 | return false
    let some (exit,_,calls,_,_,_,_) := probe true yes 100000 warm 1 | return false
    -- Both quotients fit, but the addition to the prior supply wraps.
    let large := (modulus - 1) / 7
    let some (.reverted [],_,overflow,0,supply,units,[]) := probe true yes 100000 warm 9 false 0 8 large
      | return false
    let cost := 100000 - left
    let some (.exception,0,_,0,13,13,[]) := probe true yes (cost-1) warm | return false
    let some (.returned _,0,_,0,20,20,_) := probe true yes cost warm | return false
    return same && data == EVM.write 32 7 && logs == ls && requests success == [lookup,collect] &&
      requests failed == [lookup,collect] && requests refused == [lookup] &&
      requests overflow == [lookup] && supply == large && units == large &&
      (probe true [0x41] 100000 warm).isNone &&
      (if {str(strict).lower()} then exit == Exit.reverted [] && requests calls == [lookup]
       else exit == Exit.returned data && requests calls == [lookup,collect])

theorem checkedExecution : executionOK = true := by native_decide
end
end FormalEVM.Candidate
namespace FormalEVM.Request
open Candidate Market.Liquidity.Replay
theorem delivered : {parsed} ∧ Issued ∧ executionOK = true := ⟨parsed,issued,checkedExecution⟩
end FormalEVM.Request
"""


def check(source, plan, code, at, strict, *, module=MODULE, case=exercise,
          row="issue", side="add", extra="charge"):
    parts = [f"import {module}", replay.prelude(source, plan, code, at),
             replay.admission(plan, at), replay.decoding(plan, code, at),
             market_quotes.generate(plan, code, at),
             lp.generate(plan, code, at, replay.OPS, replay.entry_steps),
             market_liquidity_logs.generate(plan, code, at),
             *replay.fragments(code, at, plan["liquidity"][row], side),
             case(plan, at, strict)]
    text = replay.auto_trust.instrument("\n".join(parts), "native", ("Candidate",))[0]
    try:
        report = replay.audit(replay.check(text))
    except subprocess.CalledProcessError as err:
        raise AssertionError(err.stdout + err.stderr) from err
    names = {item["name"].split(".")[2] for item in report["additional"]}
    assert {"parsed", "pairKernel", "lpPrice", "liquidityLogs", extra, "checkedExecution"} <= names, names


def main():
    replay.lake_build.build(MODULE, replay.MODULE, replay.ROUTER, replay.BOOT)
    base = replay.DEFAULT.read_text()
    changed = (base.replace("addLiquidity", "contribute").replace("removeLiquidity", "redeem")
                   .replace("event AddLiquidity(indexed address, indexed Nat, indexed Nat)",
                            "event AddLiquidity(address, Nat, Nat)")
                   .replace("amount <= maxTokens", "amount < maxTokens && amount <= maxTokens"))
    assert "event AddLiquidity(address, Nat, Nat)" in changed and "amount < maxTokens" in changed
    sites = set()
    for source, plan in zip((base, changed), replay.market.trade_plans([base, changed]), strict=True):
        code, at, _ = replay.market.link_runtime(plan)
        sites.add(at["issued"])
        check(source, plan, code, at, source == changed)
    assert len(sites) == 2
    print("Verified proportional issuance on two DSL layouts, including query, limits, payment, rollback, logs and gas")


if __name__ == "__main__":
    main()
