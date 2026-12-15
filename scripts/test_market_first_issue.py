"""Replay first issuance from acquire through both calls, writes and the return."""
import subprocess

import market_find
import market_liquidity_logs
import market_replay as replay
import market_seed
from test_market_liquidity_entry import variant

MODULE = "FormalEVM.IR.Auto.ServiceFirstIssue"


def exercise(at):
    return f"""section
open World World.Execution IR.Auto

def site : ServiceSeed.Site := {market_seed.site(at)}

theorem charge : ServiceCharge.Certificate code (IR.GatedBucket.rejectPC plan)
    {at['collect']} {at['perform']} {at['transferGas']} where
  collector := by native_decide
  shared := ServicePayout.shared (by native_decide) factoryLookup.gate

def Issued : Prop :=
  ∀ (p : Process) (target asset : Address) (j : World.Execution.State),
    image p = code → p.cpu = ⟨site.first,[],[]⟩ →
    (ServiceSeed.book p).current 0 = asset.val →
    (ServiceSeed.book p).current Market.Find.slot = target.val →
    eval j p = ServiceFirstIssue.result raw DSL.Exchange.Full.imports code site
      {at['perform']} {at['transferGas']} j p target asset

theorem issued : Issued := fun _ _ _ j img cpu coin factory =>
  ServiceFirstIssue.eval seed charge liquidityLogs img cpu coin factory j

def probe (machine : Bool) (registry token : EVM.Bytes) (budget : Nat)
    (warm : Bool) (ro : Bool := false) (depth : Nat := 0) :=
  let j : State :=
    {{ledger := {{state := {{current := fun _ key =>
                             if key == 0 then 400 else if key == Market.Find.slot then 300 else 0}},
                balance := fun _ => 20,
                code := fun a => if a = 400 then token else if a = 300 then registry else code}},
     warm := fun _ => warm, warmSlot := fun _ _ => warm, depth := depth}}
  let data := EVM.write 4 123 ++ EVM.write 32 0 ++ EVM.write 32 9
  let p : Process :=
    {{env := ⟨200,200,100,7,data,budget,ro⟩, journal := j, cpu := ⟨site.first,[],[]⟩}}
  let out := if machine then eval j p else
    ServiceFirstIssue.result raw DSL.Exchange.Full.imports code site
      {at['perform']} {at['transferGas']} j p 300 400
  out.map fun o => (o.exit, o.gasLeft, o.observed, o.pending.ledger.state.transient 200 0,
    o.pending.ledger.state.current 200 1, o.pending.ledger.state.current 200 (LP.units 100),
    o.pending.ledger.state.logs)

def executionOK : Bool :=
  let yes : EVM.Bytes := [96,1,95,82,96,32,95,243]
  let found := yes.set 1 200
  let other := yes.set 1 199
  let denied : EVM.Bytes := [95,95,253]
  let cases : List (EVM.Bytes × EVM.Bytes) :=
    [(found,yes), (found,yes.set 1 0), (found,yes.set 5 31), (found,denied),
     (found,[0x41]), (other,[0x41]), (denied,[0x41]), (found.set 5 31,[0x41]), ([0x41],yes)]
  let logs :=
    [encodeLog 200 ⟨ServiceCompletion.event raw DSL.Exchange.Full.imports "AddLiquidity",[100,7,9]⟩,
     encodeLog 200 ⟨ServiceLiquidityLogs.transfer,[0,100,20]⟩]
  let requests := fun (obs : List Observation) =>
    obs.map fun o => (o.frame.codeAt.val,o.frame.readOnly,o.frame.data)
  let lookup := (300,true,Exchange.Factory.query 400)
  let collect := (400,false,(Transfer.Request.transferFrom 100 200 9).bytes)
  [true,false].all fun warm =>
    let same := cases.all fun (reg,coin) =>
      [0,104,105,5000,35000,100000].all fun g =>
        probe true reg coin g warm == probe false reg coin g warm
    same && (match probe true found yes 100000 warm, probe true found denied 100000 warm,
        probe true other [0x41] 100000 warm, probe true found [0x41] 100000 warm,
        probe true found yes 100000 warm true, probe true found yes 100000 warm false 1024 with
      | some (.returned data,left,success,0,20,20,ls), some (.reverted [],_,failed,0,0,0,[]),
        some (.reverted [],_,refused,0,0,0,[]), none, some (.exception,0,[],0,0,0,[]),
        some (.reverted [],_,[],0,0,0,[]) =>
        let cost := 100000 - left
        data == EVM.write 32 20 && logs == ls && requests success == [lookup,collect] &&
        requests failed == [lookup,collect] && requests refused == [lookup] &&
        [cost-1,cost].all (fun g => probe true found yes g warm == probe false found yes g warm) &&
        (match probe true found yes (cost-1) warm, probe true found yes cost warm with
        | some (.exception,0,_,0,0,0,[]), some (.returned _,0,_,0,20,20,_) => true
        | _,_ => false)
      | _,_,_,_,_,_ => false)

theorem checkedExecution : executionOK = true := by native_decide
end
end FormalEVM.Candidate
namespace FormalEVM.Request
open Candidate
theorem delivered : Issued ∧ executionOK = true := ⟨issued,checkedExecution⟩
end FormalEVM.Request
"""


def check(source, plan, code, at):
    parts = [f"import {MODULE}", replay.prelude(source, plan, code, at)]
    parts.extend(m.generate(plan, code, at)
                 for m in (market_find, market_seed, market_liquidity_logs))
    text = replay.auto_trust.instrument("\n".join([*parts, exercise(at)]), "native", ("Candidate",))[0]
    try:
        report = replay.audit(replay.check(text))
    except subprocess.CalledProcessError as err:
        raise AssertionError(err.stdout + err.stderr) from err
    names = {item["name"].split(".")[2] for item in report["additional"]}
    assert {"seed", "seedWrites", "factoryLookup", "charge", "liquidityLogs", "checkedExecution"} <= names


def main():
    replay.lake_build.build(MODULE, replay.MODULE, replay.ROUTER, replay.BOOT)
    base = replay.DEFAULT.read_text()
    changed = variant(base).replace("event AddLiquidity(indexed address, indexed Nat, indexed Nat)",
                                    "event AddLiquidity(address, Nat, Nat)")
    assert "event AddLiquidity(address, Nat, Nat)" in changed
    sites = set()
    for source, plan in zip((base, changed), replay.market.trade_plans([base, changed]), strict=True):
        code, at, _ = replay.market.link_runtime(plan)
        sites.add(at["registry"])
        check(source, plan, code, at)
    assert len(sites) == 2
    print("Verified first issuance on two DSL layouts, including registry, payment, rollback, logs and gas")


if __name__ == "__main__":
    main()
