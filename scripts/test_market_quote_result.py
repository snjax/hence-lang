"""Compare both reserve/price continuations to execution of two Market images."""
import subprocess

import market_price_inputs as price
import market_replay as replay
import market_reserve as reserve


MODULE = "FormalEVM.IR.Auto.ServiceReserveHistory"


def exercise(plan, code, at):
    locks = reserve.generate(plan, code, at).split("theorem reserves")[0]
    prices = price.generate(plan, code, at).split("theorem priceInputs")[0]
    return f"""import {MODULE}
namespace FormalEVM.TestQuoteResult
open World World.Execution IR.Auto DSL.Exchange

set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

def code : EVM.Bytes := {list(code)}
{locks}
{prices}

#guard ServiceReserve.checks code {at['query']} locks
#guard ServiceQuotes.balance code {at['query']} {at['reply']} {at['priceExit']} {at['reject']}
#guard ServicePriceInputs.checks code {at['reject']} {at['priceExit']} locks priceSites

def reply (x : UInt8) : EVM.Bytes := [96,x,95,82,96,32,95,243]

structure Result where
  exit : Exit
  gas : Nat
  seen : List Observation
  logs : List EVM.Storage.Log
  lock : Nat
  deriving DecidableEq, Repr

inductive Mode where
  | raw | continued | inspect

def simulate (dir : Direction) (e : Exact) (mode : Mode) (asset : EVM.Bytes) (gas : Nat)
    (static : Bool) (depth : Nat) : Option Result :=
  let value := if dir == .ethToToken then 3 else 0
  let j : State :=
    {{ledger := {{state := {{current := fun _ _ => 400}}, balance := fun _ => 20+value,
                code := fun a => if a = 400 then asset else if a = 200 then code else []}}
     warm := fun _ => true, warmSlot := fun _ _ => true, depth}}
  let f : World.Frame :=
    ⟨200,200,100,value,EVM.write 4 123 ++ EVM.write 32 5 ++ EVM.write 32 30,gas,static⟩
  let s := locks dir e
  let pc := (priceSites dir e).resume
  let (head,tail) := if ServicePriceInputs.fromValue dir e then (1,[600]) else (600,[])
  let p : Process := {{env := f, journal := j, cpu := ⟨s.acquire,head::tail,[]⟩}}
  let out := match mode with
    | .raw => eval j p
    | _ => ServiceQuoteResult.outcome j p 400 {at['query']} {at['reject']} {at['priceExit']}
        s pc dir e head tail fun b x =>
      if b.cpu.pc != pc || b.cpu.stack != x::head::tail || b.cpu.memory.length != 64 ||
          b.env.readOnly || b.journal.ledger.state.transient 200 0 != 1 then none
      else match mode with
      | .inspect => some ⟨b.journal,.returned (EVM.write 32 x),b.env.gas,b.observations⟩
      | _ => eval j b
  out.map fun o => Result.mk o.exit o.gasLeft o.observed o.pending.ledger.state.logs
    (o.pending.ledger.state.transient 200 0)

def check (dir : Direction) (e : Exact) (expected : Nat) : Bool := Id.run do
  let run := simulate dir e
  let same := fun asset gas static depth =>
    decide (run .raw asset gas static depth = run .continued asset gas static depth)
  let some result := run .inspect (reply 60) 30000 false 0 | return false
  let [obs] := result.seen | return false
  let cost := 30000 - result.gas
  let some low := run .inspect (reply 60) (cost-1) false 0 | return false
  let some edge := run .inspect (reply 60) cost false 0 | return false
  let some denied := run .inspect (reply 0) 30000 false 0 | return false
  return result.exit == Exit.returned (EVM.write 32 expected) && result.lock == 1 &&
    ServiceReserveHistory.matched 200 400 60 obs &&
    !(ServiceReserveHistory.matched 201 400 60 obs) &&
    !(ServiceReserveHistory.matched 200 401 60 obs) &&
    !(ServiceReserveHistory.matched 200 400 59 obs) &&
    result.seen.map Observation.exit == [Exit.returned (EVM.write 32 60)] &&
    low.exit == Exit.exception && low.lock == 0 && low.seen.length == 1 &&
    edge.exit == result.exit && edge.gas == 0 && denied.exit == Exit.reverted [] &&
    denied.lock == 0 && denied.seen.length == 1 &&
    [0,121,122,250,390,cost-1,cost,30000].all (fun g => same (reply 60) g false 0) &&
    [reply 0,(reply 60).set 5 31,[95,95,253],[0x41]].all (fun t => same t 30000 false 0) &&
    same (reply 60) 30000 true 0 && same (reply 60) 30000 false 1024 &&
    (run .continued [0x41] 30000 false 0).isNone

#guard check .ethToToken .input 7
#guard check .ethToToken .output 2
#guard check .tokenToEth .input 1
#guard check .tokenToEth .output 21
end FormalEVM.TestQuoteResult
"""


def main():
    replay.lake_build.build(MODULE)
    source = replay.DEFAULT.read_text()
    changed = source.replace("AddLiquidity(indexed address, indexed Nat, indexed Nat)",
                             "AddLiquidity(address, Nat, Nat)")
    plans = replay.market.trade_plans([source, changed])
    original, variant = [replay.market.link_runtime(plan) for plan in plans]
    assert all(original[1][key] != variant[1][key] for _, _, key in reserve.PATHS.values())
    for plan, (code, labels, _) in zip(plans, (original, variant), strict=True):
        try:
            replay.check(exercise(plan, code, labels))
        except subprocess.CalledProcessError as err:
            raise AssertionError(err.stdout + err.stderr) from err
    print("Checked reserve and price replay on all four direct paths and two relocated images")


if __name__ == "__main__":
    main()
