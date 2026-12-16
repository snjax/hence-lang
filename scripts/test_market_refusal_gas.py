"""Meter ABI refusal through the locked entry and both decoder families."""
import re
import subprocess

import market_replay as replay
from test_market_routes import rejected, split_routes

MODULE = "FormalEVM.IR.Auto.ServiceRefusalGas"

CLAIM = """
end FormalEVM.Candidate
namespace FormalEVM.Request
open Candidate IR.Auto.ServiceReplay
theorem delivered {p : DSL.Service.Program} (src : DSL.Service.Translation raw DSL.Exchange.Full.imports p)
    {j : World.Execution.State} {f : World.Frame} (installed : j.ledger.code f.codeAt = code)
    (native : World.Calls.precompile f.codeAt = false) (bad : denied p (World.Pure.input f))
    (paid : refusalBudget plan gates refusalCap ≤ f.gas) :
    ∃ used ≤ refusalBudget plan gates refusalCap, World.Execution.run j f =
      some ⟨j,.reverted [],f.gas-used,[]⟩ :=
  decoding.deniedFunded refusalCosts src installed native bad paid
end FormalEVM.Request
"""

# Compare the interpreter at the derived cap, at actual consumption and
# one unit below it. No value of the fee is supplied by the test.
EXERCISE = """
namespace FormalEVM.Exercise
open Candidate IR.Auto.ServiceReplay World World.Execution
set_option maxRecDepth 32000

def check (data : EVM.Bytes) (value : Nat) (locked : Bool := false) : Bool :=
  let j : State := {ledger := {state := {transient := fun _ _ => locked.toNat}, code := fun _ => code}}
  let budget := refusalBudget plan gates refusalCap
  let runAt : Nat → Bool → Option (World.Exit × Nat × Bool) := fun gas static =>
    (run j ⟨200,200,100,value,data,gas,static⟩).map fun o => (o.exit, o.gasLeft, o.observed.isEmpty)
  match runAt budget false with
  | some (World.Exit.reverted [],left,true) =>
    let consumed := budget - left
    runAt consumed true == some (.reverted [],0,true) &&
      runAt (consumed-1) false == some (.exception,0,true)
  | _ => false

def exercise (m : IR.Bucket.Method) : Bool := Id.run do
  let some h := gates.find? (·.pc == m.pc) | return false
  let some r := readers.find? (·.name == h.name) | return false
  let tag := EVM.write 4 m.tag
  let clean := tag ++ r.types.flatMap fun _ => EVM.write 32 500
  let dirty := tag ++ r.types.flatMap fun ty => EVM.write 32 (if ty == .address then 2^160 else 500)
  return (h.width == 4 || check (clean.take (h.width-1)) 0) &&
    (h.payable || check clean 1) &&
    (clean == dirty || check dirty h.payable.toNat)

#guard check [1,2,3] 0 true

#guard check [1] 0 && check [1,2] 0 && check [1,2,3] 0 && check [1,2,3,4] 0
#guard plan.methods.all exercise
#eval refusalBudget plan gates refusalCap
end FormalEVM.Exercise
"""


def certificate(source, plan, code, labels):
    text = "\n".join([f"import {MODULE}", replay.prelude(source, plan, code, labels),
                      replay.admission(plan, labels), replay.decoding(plan, code, labels, metered=True), CLAIM])
    return replay.auto_trust.instrument(text, "native", ("Candidate",))[0]


def main():
    replay.lake_build.build(MODULE, replay.MODULE, replay.BOOT)
    original = replay.DEFAULT.read_text()
    altered = split_routes(original).replace("tokenToTokenSwapInput", "hopIntoPool")
    sources = [original, altered]
    for source, plan in zip(sources, replay.market.trade_plans(sources), strict=True):
        code, labels, _ = replay.market.link_runtime(plan)
        proof = certificate(source, plan, code, labels)
        try:
            result = replay.check(proof + EXERCISE)
        except subprocess.CalledProcessError as err:
            raise AssertionError(err.stdout + err.stderr) from err
        audit = replay.audit(result)
        names = {item["name"].split(".")[2] for item in audit["additional"]}
        assert {"admission", "dispatch", "decoding"} <= names
        budget, = re.findall(r"^\d+$", result.stdout, re.MULTILINE)
        print("ABI denial budget", budget)

    # Alter the certificate alone, leaving every path and all image bytes intact.
    low = re.sub(r"def refusalCap : Nat := .*", lambda m: m[0] + " - 1", proof)
    assert low != proof
    rejected(low, {"refusalCosts"})


if __name__ == "__main__":
    main()
