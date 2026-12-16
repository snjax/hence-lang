"""Compare the complete lock-to-return continuation with the Market interpreter."""
import json
import subprocess

import market_price_inputs as price
import market_price_limits as limits
import market_replay as replay
import market_reserve as reserve
from test_market_boundaries import check_rules, split_prices


MODULE = "FormalEVM.IR.Auto.ServiceTradeResult"


def exercise(source, plan, code, at, *, strict_transfers=False, warm=True):
    locks = reserve.generate(plan, code, at).split("theorem reserves")[0]
    prices = price.generate(plan, code, at).split("theorem priceInputs")[0]
    # Use the same selector predicates and gas costs as the linked certificate.
    rules, marker, _ = limits.generate(plan, code, at).partition("\ntheorem ")
    assert marker and "def directRules" in rules
    entries = replay.market.entries(plan)
    tags = []
    for row in plan["direct"]:
        direction, exact, _ = reserve.PATHS[row["path"]]
        transfer = "true" if row["recipient"] is not None else "false"
        tags.append(f"  | .{direction}, .{exact}, {transfer} => {entries[row['name']][0]}")
    return f"""import {MODULE}
namespace FormalEVM.TestSettlement
open World World.Execution IR.Auto DSL.Exchange

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

def raw := {json.dumps(source, ensure_ascii=False)}.toUTF8.data.toList.map UInt8.toNat
def deps := DSL.Exchange.Full.imports
def code : EVM.Bytes := {list(code)}
{locks}
{prices}
{rules}
end
def tag : Direction → Exact → Bool → Nat
{chr(10).join(tags)}

#guard ServiceReserve.checks code {at['query']} locks
#guard ServiceQuotes.balance code {at['query']} {at['reply']} {at['priceExit']} {at['reject']}
#guard ServicePriceInputs.checks code {at['reject']} {at['priceExit']} locks priceSites
#guard ServiceCollect.check code {at['collect']} {at['perform']}
#guard ServicePayout.check code {at['reject']} {at['perform']} {at['transferGas']}
#guard ServiceCompletion.check raw deps code {at['tokenPaid']} {at['ethPaid']} {at['done']} {at['reply']}

-- Query returns the token reserve. Payment has its own success/failure payload.
def reply (x : UInt8) : EVM.Bytes := [96,x,95,82,96,32,95,243]
def token (pay : EVM.Bytes) : EVM.Bytes :=
  [0x36,96,36,0x14,96,UInt8.ofNat (7 + pay.length),0x57] ++ pay ++ [0x5b] ++ reply 60
def yes := token (reply 1)
def revertCode : EVM.Bytes := [95,95,253]

structure Sale where
  dir : Direction
  side : Exact
  value : Nat
  limit : Nat
  to : Address
  silent : Bool

def abi (selector : Nat) (args : List Nat) : EVM.Bytes :=
  EVM.write 4 selector ++ args.flatMap (EVM.write 32)

def Sale.data (c : Sale) : EVM.Bytes :=
  if c.silent then [] else
  let transfer := c.to != 100
  let args := match c.dir, c.side with
    | .ethToToken, .input => [c.limit,30]
    | .ethToToken, .output => [5,30]
    | .tokenToEth, _ => [5,c.limit,30]
  abi (tag c.dir c.side transfer) (args ++ if transfer then [c.to.val] else [])

structure Result where
  exit : Exit
  gas : Nat
  seen : List Observation
  logs : List EVM.Storage.Log
  lock : Nat
  balances : List Nat
  deriving DecidableEq, Repr

def Sale.request (c : Sale) (asset receiver : EVM.Bytes) (gas : Nat)
    (static : Bool := false) (depth : Nat := 0) (lock : Nat := 0) (data : EVM.Bytes := c.data) : State × World.Frame :=
  let j : State :=
    {{ledger := {{state := {{current := fun _ _ => 400, transient := fun _ _ => lock}},
                balance := fun a => if a = 200 then 20+c.value else 0,
                code := fun a => if a = 400 then asset else if a = 200 then code else receiver}}
     warm := fun _ => {str(warm).lower()}, warmSlot := fun _ _ => {str(warm).lower()}, depth}}
  (j,⟨200,200,100,c.value,data,gas,static⟩)

def simulate (c : Sale) (machine : Bool) (asset receiver : EVM.Bytes) (gas : Nat)
    (static : Bool := false) (depth : Nat := 0) (fromStart : Bool := false)
    (lock : Nat := 0) (data : EVM.Bytes := c.data) : Option Result :=
  let (j,f) := c.request asset receiver gas static depth lock data
  let s := locks c.dir c.side
  let stack := ServicePriceLimits.saved c.dir c.side c.limit c.to.val
  let p : Process :=
    {{env := f, journal := j, cpu := ⟨s.acquire,stack,[]⟩}}
  let out := if fromStart then World.Execution.run j p.env else if machine then eval j p else
    ServiceQuoteResult.outcome j p 400 {at['query']} {at['reject']} {at['priceExit']}
      s (priceSites c.dir c.side).resume c.dir c.side stack.head! stack.tail
      (ServiceSettlement.outcome raw deps code {at['reject']}
        {{payToken := {at['payToken']}, payEth := {at['payEth']},
          refund := {at['refundExcess']}, rules := directRules}}
        {at['perform']} {at['transferGas']}
        {at['sendEth']} {at['collect']} {at['ethPaid']} {at['tokenPaid']} j 400 c.to c.dir c.side c.limit)
  out.map fun o => Result.mk o.exit o.gasLeft o.observed o.pending.ledger.state.logs
    (o.pending.ledger.state.transient 200 0) ([100,200,600].map o.pending.ledger.balance)

abbrev Request := Kind × Address × EVM.Bytes
def query : Request := (.staticCall,400,abi 0x70a08231 [200])

def Result.calls (r : Result) : List Request :=
  r.seen.map fun o => (o.kind, o.frame.owner, o.frame.data)

def Result.rolledBack (r : Result) (c : Sale) : Bool :=
  r.lock == 0 && r.logs.isEmpty && r.balances == [0,20+c.value,0]

-- Out-of-gas boundary includes the warm value-call fee before stipend is returned.
def firstSuccess (c : Sale) (lo hi : Nat) : Nat → Nat
  | 0 => hi
  | k+1 =>
    if lo+1 >= hi then hi else
    let mid := (lo+hi)/2
    match simulate c true yes [0] mid with
    | some {{exit := .returned _, ..}} => firstSuccess c lo mid k
    | _ => firstSuccess c mid hi k

def verify (c : Sale) (sold bought : Nat) : Bool := Id.run do
  let purchase := c.dir == .ethToToken
  let refund := c.value - sold
  let payment := if purchase then refund else bought
  let dst := if purchase then 100 else c.to
  let callData := if purchase then abi 0xa9059cbb [c.to.val,bought] else abi 0x23b872dd [100,200,sold]
  let send : List Request := if payment == 0 then [] else [(.call payment,dst,[])]
  let expectedCalls := [query] ++ send ++ [(.call 0,400,callData)]
  let event := ServiceCompletion.event raw deps (if purchase then "TokenPurchase" else "EthPurchase")
  let result := if c.silent then [] else EVM.write 32 (if c.side == .input then bought else sold)
  let some r := simulate c false yes [0] 30000 | return false
  let edge := firstSuccess c 0 30000 15
  let some low := simulate c false yes [0] (edge-1) | return false
  let some enough := simulate c false yes [0] edge | return false
  let same := fun asset receiver gas =>
    simulate c true asset receiver gas == simulate c false asset receiver gas
  let denied := fun asset receiver calls =>
    same asset receiver 30000 && match simulate c false asset receiver 30000 with
    | some d => d.exit == Exit.reverted [] && d.rolledBack c && d.calls == calls
    | none => false
  return r.exit == Exit.returned result && r.lock == 0 && r.calls == expectedCalls &&
    r.seen.all (fun o => o.frame.sender == 200 && o.frame.readOnly == (o.kind == .staticCall)) &&
    r.seen.map Observation.exit == [Exit.returned (EVM.write 32 60)] ++
      (send.map fun _ => Exit.returned []) ++ [Exit.returned (EVM.write 32 1)] &&
    r.balances == [if dst == 100 then payment else 0,20+c.value-payment,
                   if dst == 600 then payment else 0] &&
    r.logs == [encodeLog 200 ⟨event,[100,sold,bought]⟩] &&
    low.exit == Exit.exception && low.gas == 0 && low.rolledBack c && enough.exit == r.exit &&
    [0,121,122,300,1000,9000,edge-1,edge,30000].all (same yes [0]) &&
    [reply 0,(reply 60).set 5 31,revertCode].all (fun a => denied a [0] [query]) &&
    [reply 0,(reply 1).set 5 31,revertCode].all (fun a => denied (token a) [0] expectedCalls) &&
    (payment == 0 || denied yes revertCode ([query] ++ send)) &&
    [true,false].all (fun m =>
      (simulate c m (token [0x41]) [0] 30000).isNone &&
      (simulate c m [0x41] [0] 30000).isNone) &&
    simulate c true yes [0] 30000 true == simulate c false yes [0] 30000 true &&
    simulate c true yes [0] 30000 false 1024 == simulate c false yes [0] 30000 false 1024

def rejected (c : Sale) : Bool :=
  let actual := simulate c true yes [0] 30000
  actual == simulate c false yes [0] 30000 && match actual with
    | some r => r.exit == Exit.reverted [] && r.calls == [query] && r.rolledBack c
    | none => false

-- Swap and transfer at the exact price boundary, with and without an ETH refund.
def boundary (c : Sale) (sold bought : Nat) : Bool :=
  if {str(strict_transfers).lower()} && c.to != 100 then rejected c else verify c sold bought

#guard [100,600].all fun t => boundary ⟨.ethToToken,.input,3,7,t,false⟩ 3 7
#guard [100,600].all fun t => verify ⟨.ethToToken,.output,3,3,t,false⟩ 2 5
#guard [100,600].all fun t => boundary ⟨.ethToToken,.output,2,2,t,false⟩ 2 5
#guard [100,600].all fun t => boundary ⟨.tokenToEth,.input,0,1,t,false⟩ 5 1
#guard [100,600].all fun t => boundary ⟨.tokenToEth,.output,0,21,t,false⟩ 21 5
#guard verify ⟨.ethToToken,.input,3,1,100,true⟩ 3 7
#guard rejected ⟨.ethToToken,.input,3,8,600,false⟩
#guard rejected ⟨.ethToToken,.output,1,1,600,false⟩
#guard rejected ⟨.tokenToEth,.input,0,2,600,false⟩
#guard rejected ⟨.tokenToEth,.output,0,20,600,false⟩
end FormalEVM.TestSettlement
"""


def main():
    replay.lake_build.build(MODULE)
    source = replay.DEFAULT.read_text()
    variant = source.replace("indexed address, indexed Nat, indexed Nat", "address, Nat, Nat")
    strict = split_prices(source)
    sources = [source, variant, strict]
    plans = replay.market.trade_plans(sources)
    check_rules(plans[2], True)
    layouts = [replay.market.link_runtime(plan) for plan in plans]
    assert all(layouts[0][1][key] != layouts[1][1][key] for _, _, key in reserve.PATHS.values())
    for text, plan, (code, at, _) in zip(sources, plans, layouts, strict=True):
        try:
            replay.check(exercise(text, plan, code, at, strict_transfers=text == strict))
        except subprocess.CalledProcessError as err:
            raise AssertionError(err.stdout + err.stderr) from err
    print("Checked settlement on three DSL layouts, including strict transfers, eight direct methods and receive")


if __name__ == "__main__":
    main()
