import FormalEVM.IR.Auto.ServiceRefusalAt
import FormalEVM.IR.Auto.ServiceEarlyBody

open FormalEVM DSL.Service IR.Auto.ServiceReplay
open DSL.Exchange.Full.Liquidity (frame)
open World.Execution

#print axioms RejectedAt.decoded
#print axioms Rejected.atState

-- The selected endpoint carries both the route and the static ABI decoder result.
example {p : Program} {j : State} {f : World.Frame} {st : DSL.State}
    {ep : Endpoint} {e : Entry} (valid : p.valid = true)
    (long : 4 ≤ (World.Pure.input f).data.length)
    (selected : ∃ xs, IR.ServiceRoute.route p (World.Pure.input f) = (.named ep.name,xs) ∧
      decode ep.types (((World.Pure.input f).data.drop 4).map UInt8.toNat) = some xs)
    (found : p.method ep.name = some e) (evm : refused j f) {test : DSL.Expr}
    (present : Action.rule ⟨[], .require test none⟩ none ∈ Conjunction.initial e.body)
    (failed : test.eval (frame (frameEnv (snapshot (start j f))) st f.sender.val
      (IR.ServiceRoute.values (World.Pure.input f).data 4 ep.types.length) f.readOnly) ≠ some 1) :
    RejectedAt p j f st :=
  RejectedAt.decoded valid long selected found evm fun rs =>
    Conjunction.fails present failed _ rs

-- Keep the same calldata and vary only the state. The failure consumes no
-- external answers. An additional answer makes the execution inadmissible.
private def checkEntry : Entry :=
  ⟨"check",[.uint],[],false,
    .branch [] (.lt (.lit 0) (.scalar "minimum"))
      (.finish [.rule ⟨[], .require (.le (.scalar "minimum") (.arg 0)) none⟩ none] [])
      (.finish [] [])⟩

private def sample : Program :=
  { base := {contract := {name := "Threshold", scalars := ["minimum"], methods := []}},
    methods := [checkEntry] }

private def input : EVM.Input :=
  ⟨EVM.write 4 (EVM.methodID checkEntry.canonical) ++ EVM.write 32 7 ++ [0xab],0⟩

private def runAt (minimum : Nat) (rs : List Answer := []) :=
  let key := IR.ServiceRoute.route sample input
  sample.execute key.1 {self := 10,balance := 0}
    {args := key.2, read := DSL.replace DSL.empty (.scalar "minimum") minimum} rs

#guard sample.valid
#guard IR.ServiceRoute.route sample input == (.named "check",[7])
#guard runAt 8 == DSL.Service.reject []
#guard runAt 8 [.abi (.returned 1)] == none
#guard (runAt 7).map (·.result) == some (.success [])
#guard (runAt 0).map (·.result) == some (.success [])
#guard !{sample with methods := [checkEntry,checkEntry]}.valid
