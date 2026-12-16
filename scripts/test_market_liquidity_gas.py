"""Check LP funding against the interpreter on two independently linked images."""
import subprocess

import market_find
import market_liquidity_logs
import market_liquidity_pay
import market_replay as replay
import market_seed
from test_market_liquidity_entry import variant
from test_market_liquidity_pay import controls

MODULE = "FormalEVM.IR.Auto.ServiceLiquidityGas"


def exercise(at):
    charge = (f"IR.Auto.ServiceCharge.Certificate code (IR.GatedBucket.rejectPC plan) "
              f"{at['collect']} {at['perform']} {at['transferGas']}")
    pay = market_liquidity_pay.claim(at)
    return f"""section
open World World.Execution IR.Auto IR.Auto.ServiceLiquidityGas
open DSL.Exchange.Full (imports)

def site : ServiceSeed.Site := {market_seed.site(at)}

theorem charge : {charge} where
  collector := by native_decide
  shared := ServicePayout.shared (by native_decide) factoryLookup.gate

theorem payment : {pay} where
  logs := liquidityLogs
  shared := charge.shared
  checked := by native_decide

#check issueEval charge liquidityLogs
#check redeemEval payment
#check seedEval seed charge liquidityLogs

inductive Kind | first | credit | debit deriving BEq

def metered : ServiceSwapGas.Limits := ⟨some (16,16),some (16,16)⟩

def budget (mode : Kind) (c : ServiceSwapGas.Limits) (priceRegistry := true) :=
  match mode with
  | .first => seedBudget raw imports code site.issued c (if priceRegistry then c.query else none)
  | .credit => issueBudget raw imports code site.issued c
  | .debit => redeemBudget raw imports code {at['removed']} c

def probe (mode : Kind) (machine warm : Bool) (g : Nat)
    (registry token receiver : EVM.Bytes) (depth : Nat := 0) :=
  let j : State :=
    {{ledger := {{state := {{current := fun _ key =>
                              if key == 0 then 400 else if key == Market.Find.slot then 300 else 0,
                          transient := fun a key => if mode != .first && a == 200 && key == 0 then 1 else 0}},
                balance := fun _ => 20,
                code := fun a => if a = 400 then token else if a = 300 then registry else
                  if a = 100 then receiver else code}},
     warm := fun _ => warm, warmSlot := fun _ _ => warm, depth := depth}}
  let data := EVM.write 4 123 ++ EVM.write 32 0 ++ EVM.write 32 9
  let cpu : EVM.Frame := match mode with
    | .first => ⟨site.first,[],[]⟩
    | .credit => ⟨site.collect,[9,site.issued,9,20,13],List.replicate 64 0⟩
    | .debit => ⟨{at['refundShares']},[0,100,7,0,0,0,0,7,9,13],List.replicate 64 0⟩
  let p : Process := {{env := ⟨200,200,100,7,data,g,false⟩, journal := j, cpu := cpu}}
  let out := if machine then eval j p else match mode with
    | .first => ServiceFirstIssue.result raw imports code site {at['perform']} {at['transferGas']} j p 300 400
    | .credit => ServiceCharge.outcome j p {at['perform']} {at['transferGas']} site.issued 9 400 [9,20,13]
        (ServiceLiquidityLogs.issueResult raw imports code site.issued 9 20 j)
    | .debit => ServicePayEth.sendThen j p p.env.sender 7 [7,9,13]
        (ServiceLiquidityPay.payToken raw imports code {at['perform']} {at['transferGas']}
          {at['removed']} 7 9 [13] j 400)
  out.map fun o => (o.exit, o.gasLeft, o.observed, o.pending.ledger.state.transient 200 0,
    o.pending.ledger.state.current 200 1, o.pending.ledger.state.logs)

def checks (mode : Kind) (warm : Bool) : Bool := Id.run do
  let cap := budget mode metered
  let loose := budget mode {{}}
  let yes : EVM.Bytes := [96,1,95,82,96,32,95,243]
  let found := yes.set 1 200
  let revertCode : EVM.Bytes := [95,95,253]
  let burn : EVM.Bytes := [95,86]
  let test := fun g reg coin user d =>
    let a := probe mode true warm g reg coin user d
    let b := probe mode false warm g reg coin user d
    if a == b then a else none
  let some (.returned data,left,obs,0,shares,logs) := test cap found yes [] 0 | return false
  let some (.returned _,more,_,0,_,_) := test (cap+1000) found yes [] 0 | return false
  let some (.exception,0,_,_,_,_) := test 1 found yes [] 0 | return false
  let fails := fun g reg coin user d => match test g reg coin user d with
    | some (.reverted [],_,_,_,0,[]) => true
    | _ => false
  let unpriced := fun g reg coin => match test (3*g) reg coin [] 0 with
    | some (.reverted [],remaining,_,_,0,[]) => remaining + g < 3*g
    | _ => false
  let calls := obs.filter fun x => x.frame.owner != 100
  return left + 1000 == more && logs.length == 2 && shares == (if mode == .first then 20 else 0) &&
    data == (if mode == .debit then EVM.write 32 7 ++ EVM.write 32 9 else EVM.write 32 20) &&
    calls.length == (if mode == .first then 2 else 1) &&
    calls.all (fun x => x.frame.gas >= 16 && x.frame.gas - x.gasLeft == 16) &&
    [yes.set 1 0,yes.set 5 31,revertCode].all (fun coin => fails cap found coin [] 0) &&
    fails cap found yes [] 1024 && fails loose found burn [] 0 && unpriced loose found burn &&
    [true,false].all (fun machine => (probe mode machine warm cap found [0x41] []).isNone) &&
    (mode != .debit || fails cap found yes revertCode 0) &&
    (mode != .first || ([found.set 1 199,found.set 5 31,revertCode].all
      (fun reg => fails cap reg [0x41] [] 0) && unpriced (budget mode metered false) burn yes))

def paths : List Kind := [.first,.credit,.debit]
def executionOK := paths.all fun m => [true,false].all (checks m)
theorem tested : executionOK = true := by native_decide
#eval IO.println s!"LP budgets {{paths.map fun m => (budget m metered,budget m {{}})}}"
end
end FormalEVM.Candidate
namespace FormalEVM.Request
open Candidate
theorem delivered : {market_seed.claim(at)} ∧ {charge} ∧ {pay} ∧
    executionOK = true ∧ controlsOK = true := ⟨seed,charge,payment,tested,controls⟩
end FormalEVM.Request
"""


def check(source, plan, code, at):
    parts = [f"import {MODULE}", replay.prelude(source, plan, code, at)]
    parts.extend(m.generate(plan, code, at)
                 for m in (market_find, market_seed, market_liquidity_logs))
    parts.extend((controls(code, at), exercise(at)))
    text = replay.auto_trust.instrument("\n".join(parts), "native", ("Candidate",))[0]
    try:
        result = replay.check(text)
        report = replay.audit(result)
    except subprocess.CalledProcessError as error:
        raise AssertionError(error.stdout + error.stderr) from error
    names = {item["name"].split(".")[2] for item in report["additional"]}
    assert {"seed", "charge", "liquidityLogs", "payment", "controls", "tested"} <= names
    row, = (s for s in result.stdout.splitlines() if s.startswith("LP budgets "))
    print(row)
    return row


def main():
    replay.lake_build.build(MODULE, replay.MODULE, replay.BOOT, replay.ROUTER)
    base = replay.DEFAULT.read_text()
    changed = variant(base).replace("indexed address, indexed Nat, indexed Nat",
                                    "address, Nat, Nat")
    plans = replay.market.trade_plans([base, changed])
    rows, sites = set(), set()
    for source, plan in zip((base, changed), plans, strict=True):
        code, at, _ = replay.market.link_runtime(plan)
        sites.add(at["registry"])
        rows.add(check(source, plan, code, at))
    assert len(rows) == len(sites) == 2
    print("LP funding verified on two DSL layouts, including unmetered child calls and refusals")


if __name__ == "__main__":
    main()
