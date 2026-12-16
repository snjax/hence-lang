"""Check direct trade funding from entry and from acquire against the cold interpreter."""
import subprocess

import market_replay as replay
import test_market_settlement as settlement
from test_market_boundaries import split_prices
from test_market_trades import guarded

MODULE = "FormalEVM.IR.Auto.ServiceTradeFrame"


CHECKS = """
def consistent (c : Sale) (asset receiver : EVM.Bytes) (g : Nat)
    (depth := 0) : Option Result := do
  let r ← simulate c true asset receiver g false depth
  guard (some r == simulate c false asset receiver g false depth)
  return r

def reverts (c : Sale) (asset receiver : EVM.Bytes) (g : Nat)
    (depth := 0) : Bool :=
  match consistent c asset receiver g depth with
  | some r => r.exit == Exit.reverted [] && r.logs.isEmpty && r.lock == 0 &&
      r.balances == [0,20+c.value,0]
  | none => false

def checkBudget (c : Sale) (amount : Nat) : Bool := Id.run do
  let g := threshold c metered
  let unpriced := threshold c {}
  let some r := consistent c yes [0] g | return false
  let some more := consistent c yes [0] (1000+g) | return false
  let some extra := consistent c yes [0] unpriced | return false
  let some low := consistent c yes [0] 121 | return false
  let calls := r.seen.filter fun x => x.frame.owner == 400
  let charges := calls.map fun x => x.frame.gas - x.gasLeft
  let eth := c.dir == .tokenToEth || (c.side == .output && c.value > amount)
  -- SSTORE under STATICCALL and a jump to non-JUMPDEST both consume
  -- the child's whole grant; the caller must still have room to reject.
  let burnRead : EVM.Bytes := [95,95,85]
  let burnTransfer := token [95,86]
  let onlyQuery : Limits := {query := metered.query}
  let onlyTransfer : Limits := {transfer := metered.transfer}
  return r.exit == Exit.returned (if c.silent then [] else EVM.write 32 amount) &&
    charges == [38,37] && calls.all (fun x => x.frame.gas ≥ 38) && r.lock == 0 && r.logs.length == 1 &&
    more.exit == r.exit && more.gas == r.gas + 1000 &&
    extra.exit == r.exit && extra.gas + g == r.gas + unpriced &&
    low.exit == Exit.exception && low.gas == 0 &&
    [reply 0,(reply 1).set 5 31,revertCode].all (fun payload =>
      reverts c payload [0] g && reverts c (token payload) [0] g) &&
    (!eth || reverts c yes revertCode g) &&
    reverts c yes [0] g 1024 &&
    reverts c burnRead [0] unpriced && reverts c burnTransfer [0] unpriced &&
    reverts c burnRead [0] (threshold c onlyTransfer) &&
    reverts c burnTransfer [0] (threshold c onlyQuery) &&
    [true,false].all (fun machine =>
      (simulate c machine [0x41] [0] unpriced).isNone &&
      (simulate c machine (token [0x41]) [0] unpriced).isNone)

def trades : List Sale := [
  ⟨.ethToToken,.input,3,1,100,false⟩, ⟨.ethToToken,.output,3,3,100,false⟩,
  ⟨.tokenToEth,.input,0,1,100,false⟩, ⟨.tokenToEth,.output,0,23,100,false⟩]

def orders : List Sale :=
  trades ++ (trades.map fun c => {c with to := 600}) ++ [⟨.ethToToken,.input,3,1,100,true⟩]

def progress (c : Sale) (gas : Nat) : Bool := Id.run do
  -- The strict recipient layout rejects a sale of 5 at equality.
  -- Increase that input to reach the token payment in every variant.
  let data := if tight && c.dir == .tokenToEth && c.side == .input && c.to != 100 then
    abi (tag c.dir c.side true) [8,c.limit,30,c.to.val] else c.data
  let (j,f) := c.request yes [0] gas (data := data)
  let (bad,_) := c.request (token [0x41]) [0] gas (data := data)
  let some o := World.Execution.run j f | return false
  return o.exit.success && Coverage.Probe.checks 1024 j f && !Coverage.Probe.checks 1 j f &&
    !Coverage.Probe.checks 1024 bad f && (World.Execution.run bad f).isNone

def entryChecks (c : Sale) : Bool := Id.run do
  let cap := frame c metered
  let full := frame c {}
  let fee := cap - threshold c metered
  let some ok := simulate c true yes [0] cap (fromStart := true) | return false
  let some busy := simulate c true yes [0] cap (fromStart := true) (lock := 1) | return false
  let invalid := if c.silent then {c with value := 0} else c
  let some bad := simulate invalid true yes [0] cap (fromStart := true)
      (data := c.data.take 4) | return false
  let burns := fun x => match simulate c true x [0] full (fromStart := true) with
    | some r => r.exit == Exit.reverted [] && r.lock == 0 && r.logs.isEmpty && !r.seen.isEmpty
    | none => false
  return progress c cap && (selectOrder c).isNone == c.silent && fee > 115 && full == threshold c {} + fee &&
    some ok == consistent c yes [0] (threshold c metered) &&
    simulate c true yes [0] full (fromStart := true) == consistent c yes [0] (threshold c {}) &&
    busy.exit == Exit.reverted [] && busy.gas + 120 == cap && busy.seen.isEmpty &&
    bad.exit == Exit.reverted [] && bad.seen.isEmpty &&
    burns [95,95,85] && burns (token [95,86])

#guard orders.length == 9 && orders.all entryChecks
#eval IO.println s!"Frame gas {orders.map (fun c => (frame c metered,frame c {}))}"

#guard [metered,{}].all fun c =>
  overall c == (trades.map (fun t => threshold t c)).foldl max 0
#eval IO.println s!"Swap gas {trades.map (fun c => (threshold c metered,threshold c {}))}"
#guard [100,600].all fun t => checkBudget ⟨.ethToToken,.input,3,1,t,false⟩ 7
#guard [100,600].all fun t => checkBudget ⟨.ethToToken,.output,3,3,t,false⟩ 2
#guard checkBudget ⟨.ethToToken,.output,2,2,100,false⟩ 2
#guard checkBudget ⟨.tokenToEth,.input,0,1,100,false⟩ 1
#guard let c : Sale := ⟨.tokenToEth,.input,0,1,600,false⟩
       if tight then reverts c yes [0] (threshold c metered) else checkBudget c 1
#guard [100,600].all fun t => checkBudget ⟨.tokenToEth,.output,0,23,t,false⟩ 21
#guard checkBudget ⟨.ethToToken,.input,3,1,100,true⟩ 7
#guard ([⟨.ethToToken,.input,3,8,600,false⟩,⟨.ethToToken,.output,1,1,600,false⟩,
         ⟨.tokenToEth,.input,0,2,600,false⟩,⟨.tokenToEth,.output,0,20,600,false⟩] :
        List Sale).all fun c => reverts c yes [0] (threshold c metered)
end FormalEVM.TestSettlement
"""


def exercise(source, plan, code, at):
    prefix, marker, _ = settlement.exercise(source, plan, code, at, warm=False).partition("abbrev Request")
    imports, namespace, body = prefix.partition("namespace FormalEVM.TestSettlement")
    assert marker and namespace
    tight, = (r["strict"] for r in plan["direct"]
              if r["path"] == "tokenInput" and r["recipient"] is not None)
    return f"""import {MODULE}
import FormalEVM.World.CodeProbe
{imports}
{guarded(source, plan, code, at)}
{namespace}
{body}
open IR.Auto.ServiceSwapGas
#check IR.Auto.ServiceSettlement.Certificate.funded
def tight := {str(tight).lower()}
def targets : ServicePriceLimits.Targets :=
  {{payToken := {at['payToken']}, payEth := {at['payEth']},
    refund := {at['refundExcess']}, rules := directRules}}
def threshold (c : Sale) (limits : Limits) :=
  budget raw deps code {at['reject']} {at['priceExit']} targets
    {at['ethPaid']} {at['tokenPaid']} c.dir c.side limits
def overall (limits : Limits) :=
  budgetAll raw deps code {at['reject']} {at['priceExit']} targets
    {at['ethPaid']} {at['tokenPaid']} limits
-- Charge measured for the synthetic peer, not a universal token cost.
-- Dispatcher costs 21, reply 16, jump destination 1 for balanceOf.
def metered : Limits := ⟨some (38,38),some (37,37)⟩
def selectOrder (c : Sale) : ServiceTradeEntry.Call :=
  Candidate.trades.find? fun r => !c.silent && IR.ServiceRoute.tag r.endpoint == tag c.dir c.side (c.to != 100)
def frame (c : Sale) (limits : Limits) :=
  ServiceTradeEntry.frameBudget Candidate.plan {at['receive']} Candidate.gates Candidate.guardCosts
    raw deps code {at['priceExit']} targets {at['ethPaid']} {at['tokenPaid']} (selectOrder c) limits
{CHECKS}"""


def main():
    replay.lake_build.build("FormalEVM.World.CodeProbe", MODULE, settlement.MODULE, replay.BOOT, replay.MODULE)
    source = replay.DEFAULT.read_text()
    variants = [source, source.replace("indexed address, indexed Nat, indexed Nat", "address, Nat, Nat"),
                split_prices(source)]
    plans = replay.market.trade_plans(variants)
    reports, positions = set(), set()
    for text, plan in zip(variants, plans, strict=True):
        code, at, _ = replay.market.link_runtime(plan)
        positions.add(at["tokenPaid"])
        try:
            report = replay.check(exercise(text, plan, code, at))
        except subprocess.CalledProcessError as err:
            raise AssertionError(err.stdout + err.stderr) from err
        row, = (line for line in report.stdout.splitlines() if line.startswith("Swap gas"))
        frame, = (line for line in report.stdout.splitlines() if line.startswith("Frame gas"))
        print(frame)
        print(row)
        reports.add(row)
    assert len(reports) == len(variants) and len(positions) > 1


if __name__ == "__main__":
    main()
