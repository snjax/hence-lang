"""Replay priced routes through both external calls, log, unlock and return."""
import subprocess

import market_replay as replay
import market_trades
import test_market_routes as routes
from market_peer_payment import sites


MODULE = "FormalEVM.IR.Auto.ServiceRouteSettlement"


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
    def hop(side):
        return next(f"hop{i}" for i, r in enumerate(plan["routes"]) if r["path"] == side)

    ri, ro = hop("Input"), hop("Output")
    accept_i, deny_i = schedule(code, at["riPrice"])
    accept_o, deny_o = schedule(code, at["roPrice"])
    assert (deny_i is None) == changed and deny_o is not None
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

def reply (x : UInt8) : EVM.Bytes := [96,x,95,82,96,32,95,243]
structure Result where
  exit : Exit
  gas : Nat
  seen : List Observation
  logs : List EVM.Storage.Log
  lock : Nat
  balance : Nat
  deriving DecidableEq, Repr

def runCase (r : Hop) (price quote fee gas : Nat) (direct : Bool) : Option Result :=
  let j : State :=
    {{ledger := {{state := {{current := fun _ _ => 400}}, balance := fun _ => 20,
                code := fun a => if a = 400 then reply 1 else if a = 500 then reply 9 else code}}
     warm := fun _ => true, warmSlot := fun _ _ => true}}
  let data := EVM.write 4 123 ++ EVM.write 32 5 ++ EVM.write 32 7 ++ EVM.write 32 3 ++ EVM.write 32 1000
  let stack := if r.exact == .input then [price,500,600] else [price,quote,500,600]
  let p : Process :=
    {{env := ⟨200,200,100,0,data,gas,false⟩, journal := {{j with ledger := {{j.ledger with state :=
         {{j.ledger.state with transient := fun _ _ => 1}}}}}},
     cpu := ⟨(settlements r.exact).price,stack,List.replicate 64 42⟩}}
  let actual := if direct then eval j p else
    ServiceRouteSettlement.outcome raw DSL.Exchange.Full.imports code settlements
      {at['collect']} {at['perform']} {at['transferGas']} {at['ethPaid']} {at['peerInput']} {at['peerOutput']}
      j p r price quote 400 500 600 fee
  actual.map fun o => Result.mk o.exit o.gasLeft o.observed o.pending.ledger.state.logs
    (o.pending.ledger.state.transient 200 0) (o.pending.ledger.balance 500)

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
end FormalEVM.TestRouteSettlement
"""


def main():
    replay.lake_build.build(MODULE, routes.routes.MODULE, replay.MODULE, replay.BOOT)
    source = replay.DEFAULT.read_text()
    sources = [source, variant(source)]
    plans = replay.market.trade_plans(sources)
    addresses = []
    for changed, (raw, plan) in enumerate(zip(sources, plans, strict=True)):
        code, at, _ = replay.market.link_runtime(plan)
        addresses.append(at["roPrice"])
        text = (f"import {MODULE}\n" + routes.certificate(raw, plan, code, at) +
                exercise(plan, code, at, bool(changed)))
        try:
            report = replay.audit(replay.check(text))
        except subprocess.CalledProcessError as err:
            raise AssertionError(err.stdout + err.stderr) from err
        names = {item["name"].split(".")[2] for item in report["additional"]}
        assert {"routed", "routedLimit0_block0", "routedLimit1_block0"} <= names
    assert addresses[0] != addresses[1]
    print("Verified both route settlements, empty and strict limits, revert and out-of-gas boundaries")


if __name__ == "__main__":
    main()
