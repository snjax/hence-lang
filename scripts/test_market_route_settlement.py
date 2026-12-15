"""Replay route pricing, limit checks, external calls, log, unlock and return."""
import subprocess

import market_replay as replay
import market_trades
import market_routes as routes
from market_peer_payment import sites


MODULE = "FormalEVM.IR.Auto.ServiceRouteSettlement"
PRICING = "FormalEVM.IR.Auto.ServiceRouteReserve"


def certificate(source, plan, code, at):
    text = "\n".join([
        f"import {MODULE}\nimport {PRICING}", replay.prelude(source, plan, code, at),
        replay.admission(plan, at), replay.decoding(plan, code, at),
        replay.market_quotes.generate(plan, code, at),
        routes.generate(plan, code, at, replay.OPS, replay.entry_steps),
        replay.market_peer_quote.generate(plan, code, at),
        replay.market_routed_price.generate(plan, code, at),
        f"""theorem routePrices : IR.Auto.ServiceRoutePrice.Certificate code peerSites settlements
    {at['query']} reject {at['priceExit']} {at['peerQuote']} := ⟨routed.reserve, peerQuote, routedPrice⟩
end FormalEVM.Candidate
namespace FormalEVM.Request
open Candidate
theorem delivered : {routes.claim(at, execution=True)} ∧
    IR.Auto.ServiceRoutePrice.History code peerSites settlements
      {at['query']} reject {at['priceExit']} {at['peerQuote']} :=
  ⟨routed.execution, routePrices.history⟩
end FormalEVM.Request
"""])
    return replay.auto_trust.instrument(text, "native", ("Candidate",))[0]


def variant(source):
    head, tail = source.split("  transition routeInput(")
    return head + "  transition routeInput(" + tail.replace(
        "    require eth >= minEth\n", "").replace(
        "require sold <= maxTokens && eth <= maxEth",
        "require eth < maxEth && sold <= maxTokens && sold < maxTokens")


def schedule(code, pc):
    """Meter the accepted path and the first jump to reject from decoded bytes."""
    steps = market_trades.block(code, pc, replay.OPS)
    assert steps.count("branch") <= 1
    costs = [3 if isinstance(op, tuple) else replay.OPS[op][1] for op in steps]
    return sum(costs), sum(costs[:steps.index("branch")+1]) if "branch" in steps else None


def exercise(plan, code, at, changed):
    def hop(side, lookup=True):
        return next(f"hop{i}" for i, r in enumerate(plan["routes"])
                    if r["path"] == side and r["lookup"] == lookup)

    ri, ro = hop("Input"), hop("Output")
    accept_i, deny_i = schedule(code, at["riPrice"])
    accept_o, deny_o = schedule(code, at["roPrice"])
    assert (deny_i is None) == changed and deny_o is not None
    fee_i = str(accept_i) if changed else f"if ok then {accept_i} else {deny_i}"
    # Arguments [5, 7, 3, 1000]. Test the exact boundary in the original
    # source and make it fail for each strict inequality in the new source.
    guards = (f"""#guard paid {ri} 2 0 {accept_i} 5 2 9
#guard paid {ro} 6 2 {accept_o} 6 2 6
#guard denied {ro} 7 2 {deny_o}
#guard denied {ro} 6 3 {deny_o}""" if changed else
              f"""#guard paid {ri} 3 0 {accept_i} 5 3 9
#guard paid {ro} 7 3 {accept_o} 7 3 7
#guard denied {ri} 2 0 {deny_i}
#guard denied {ro} 8 3 {deny_o}
#guard denied {ro} 7 4 {deny_o}""")
    return f"""
namespace FormalEVM.TestRouteSettlement
open Candidate World World.Execution IR.Auto ServiceRoutes
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

def ev := ServiceCompletion.event raw DSL.Exchange.Full.imports "EthPurchase"
#guard ServiceCompletion.check raw DSL.Exchange.Full.imports code {at['tokenPaid']} {at['ethPaid']} {at['done']} {at['reply']}
#guard ServicePeerPayment.checks code {at['reject']} {at['ethPaid']} {sites(at)}
#guard ServiceCollect.check code {at['collect']} {at['perform']}
#guard ServicePayout.check code {at['reject']} {at['perform']} {at['transferGas']}
#guard ServicePeerQuote.check code {at['query']} {at['reject']} {at['routeOutputPricing']} {at['peerQuote']} {at['roReserve']}
#guard ServiceQuotes.balance code {at['query']} {at['reply']} {at['priceExit']} {at['reject']}
#guard Exchange.Price.check code {at['priceInput']} {at['reject']} {at['priceExit']} .input
#guard Exchange.Price.check code {at['priceOutput']} {at['reject']} {at['priceExit']} .output

def reply (x : UInt8) : EVM.Bytes := [96,x,95,82,96,32,95,243]
structure Result where
  exit : Exit
  gas : Nat
  seen : List Observation
  logs : List EVM.Storage.Log
  lock : Nat
  balance : Nat
  deriving DecidableEq, Repr

def simulate (gas : Nat) (cpu : EVM.Frame) (asset peer : EVM.Bytes)
    (run : State → Process → Option Outcome) : Option Result :=
  let j : State :=
    {{ledger := {{state := {{current := fun _ _ => 400}}, balance := fun _ => 20,
                code := fun a => if a = 400 then asset else if a = 500 then peer else code}}
     warm := fun _ => true, warmSlot := fun _ _ => true}}
  let data := EVM.write 4 123 ++ EVM.write 32 5 ++ EVM.write 32 7 ++ EVM.write 32 3 ++ EVM.write 32 1000
  let p : Process :=
    {{env := ⟨200,200,100,0,data,gas,false⟩, cpu, journal := {{j with ledger := {{j.ledger with state :=
         {{j.ledger.state with transient := fun _ _ => 1}}}}}}}}
  (run j p).map fun o => Result.mk o.exit o.gasLeft o.observed o.pending.ledger.state.logs
    (o.pending.ledger.state.transient 200 0) (o.pending.ledger.balance 500)

def settle (j : State) (p : Process) (r : Hop) (price quote fee : Nat) :=
  ServiceRouteSettlement.outcome raw DSL.Exchange.Full.imports code settlements
    {at['collect']} {at['perform']} {at['transferGas']} {at['ethPaid']} {at['peerInput']} {at['peerOutput']}
    j p r price quote 400 500 600 fee

def runCase (r : Hop) (price quote fee gas : Nat) (direct : Bool) :=
  let stack := if r.exact == .input then [price,500,600] else [price,quote,500,600]
  simulate gas ⟨(settlements r.exact).price,stack,List.replicate 64 42⟩ (reply 1) (reply 9)
    fun j p => if direct then eval j p else settle j p r price quote fee

def paid (r : Hop) (price quote fee sold value answer : Nat) :=
  match runCase r price quote fee 20000 false with
  | some x => decide (runCase r price quote fee 20000 true = some x ∧
      x.exit = Exit.returned (EVM.write 32 answer) ∧
      x.seen.map (fun (o : Observation) => o.frame.owner) = [400,500] ∧
      x.logs = [encodeLog 200 ⟨ev,[100,sold,value]⟩] ∧ x.balance = 20 + value ∧ x.lock = 0)
  | none => false

def denied (r : Hop) (price quote fee : Nat) :=
  [4,5,17].all fun extra =>
    let answer := some (Result.mk (if extra < 5 then .exception else .reverted [])
      (extra - 5) [] [] 0 20)
    decide (runCase r price quote fee (fee + extra) true = answer ∧
      runCase r price quote fee (fee + extra) false = answer)

{guards}

-- Answer the 36-byte reserve or peer quote with a variable word. The
-- subsequent transferFrom and peer swap return 1 and 9 respectively.
def assetCode (read write : UInt8) : EVM.Bytes :=
  [0x36,0x60,36,0x14,0x60,15,0x57] ++ reply write ++ [0x5b] ++ reply read

def fromPrice (r : Hop) (reserve quote : UInt8) (direct : Bool) :=
  let memory := if r.lookup then List.replicate 64 42 else []
  simulate 40000 ⟨(peerSites r.exact).2,[500,600],memory⟩ (assetCode reserve 1) (assetCode quote 9)
    fun j p =>
      if direct then eval j p else
      let k : ServiceRoutePrice.Continue := fun b x n =>
        let ok := ServiceRouteSettlement.accepts r (snapshot b) x n
        let fee := if r.exact == .input then ({fee_i}) else if ok then {accept_o} else {deny_o}
        if n != (if r.exact == .input then 5 else quote.toNat) ||
            b.cpu.pc != (settlements r.exact).price ||
            b.cpu.stack != ServiceRouteSettlement.stack r.exact x n 500 600 ||
            b.cpu.memory.length != 64 || b.journal.ledger.state.transient 200 0 != 1 then none
        else settle j b r x n fee
      match r.exact with
      | .input => ServiceRoutePrice.input j p {at['query']} {at['reject']} {at['priceExit']} settlements 400 500 600 k
      | .output => ServiceRoutePrice.output j p {at['query']} {at['reject']} {at['priceExit']} {at['peerQuote']} settlements 400 500 600 k

def priced (r : Hop) (reserve quote : UInt8) (expected : Option (Nat × Nat)) : Bool := Id.run do
  let some x := fromPrice r reserve quote false | return false
  let reads : List (Address × Kind) :=
    (if r.exact == .input then [] else [(500,.staticCall)]) ++ [(400,.staticCall)]
  let calls := x.seen.map fun a => (a.frame.owner,a.kind)
  unless fromPrice r reserve quote true == some x && x.lock == 0 do return false
  let some obs := x.seen[reads.length-1]? | return false
  unless ServiceReserveHistory.matched 200 400 reserve.toNat obs &&
    !(ServiceReserveHistory.matched 200 500 reserve.toNat obs) &&
    !(ServiceReserveHistory.matched 200 400 (reserve.toNat+1) obs) do return false
  if r.exact == .output then
    let first := x.seen.head?
    let some peer := first | return false
    let req := DSL.Service.Invocation.abi 500 0 Market.Peer.quoteSig [5] .abi .closed
    unless ServiceRouteSource.matchRead 200 req (.abi (.returned quote.toNat)) peer &&
      !(ServiceRouteSource.matchRead 200 req (.abi (.returned (quote.toNat+1))) peer) &&
      !(ServiceRouteSource.matchRead 200 req (.abi (.returned quote.toNat)) obs) do return false
  match expected with
  | none =>
    return x.exit == .reverted [] && x.balance == 20 && x.logs.isEmpty && calls == reads
  | some (sold,value) =>
    let answer := if r.exact == .input then 9 else sold
    return x.exit == .returned (EVM.write 32 answer) && x.balance == 20 + value &&
      x.logs == [encodeLog 200 ⟨ev,[100,sold,value]⟩] &&
      calls == reads ++ [(400,.call 0),(500,.call value)]

#guard priced {ri} 20 0 (some (5,3))
#guard priced {hop('Input', False)} 30 0 {"(some (5,2))" if changed else "none"}
#guard priced {ri} 0 0 none
-- A zero quote is not a failed STATICCALL. With positive reserves, the
-- exact-output formula rounds it up to one sold token and sends zero ETH.
#guard priced {ro} 20 0 (some (1,0))
#guard priced {ro} 20 1 (some (2,1))
#guard priced {hop('Output', False)} 20 2 (some (3,2))
#guard priced {ro} 20 3 {"none" if changed else "(some (4,3))"}
#guard priced {ro} 60 2 {"none" if changed else "(some (7,2))"}
#guard priced {ro} 20 4 none
#guard priced {ro} 20 20 none
#guard priced {ro} 0 0 none
end FormalEVM.TestRouteSettlement
"""


def main():
    # Check the original DSL's inclusive bounds alongside generated route variants.
    # Both direct and routed settlement reuse Trade.slippage.
    replay.lake_build.build("FormalEVM.DSL.Exchange.Route.Peer", MODULE, PRICING,
                            routes.MODULE, replay.MODULE, replay.BOOT)
    source = replay.DEFAULT.read_text()
    sources = [source, variant(source)]
    plans = replay.market.trade_plans(sources)
    addresses = []
    for changed, (raw, plan) in enumerate(zip(sources, plans, strict=True)):
        code, at, _ = replay.market.link_runtime(plan)
        addresses.append(at["roPrice"])
        text = certificate(raw, plan, code, at) + exercise(plan, code, at, bool(changed))
        try:
            report = replay.audit(replay.check(text))
        except subprocess.CalledProcessError as err:
            raise AssertionError(err.stdout + err.stderr) from err
        names = {item["name"].split(".")[2] for item in report["additional"]}
        assert {"routed", "routedLimit0_block0", "routedLimit1_block0", "peerQuote", "routedPrice"} <= names
    assert addresses[0] != addresses[1]
    print("Verified both priced routes, variable peer replies, empty and strict limits, revert and out-of-gas boundaries")


if __name__ == "__main__":
    main()
