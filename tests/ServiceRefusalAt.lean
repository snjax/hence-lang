import FormalEVM.IR.Auto.ServiceBranchGuard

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

#print axioms BranchGuard.certify

private def rule : BranchGuard := ⟨"check",[(.lt (.lit 0) (.scalar "minimum"),true)],
  .le (.scalar "minimum") (.arg 0)⟩

private def ctx (n : Nat) : DSL.Context :=
  {args := [7], read := DSL.replace DSL.empty (.scalar "minimum") n}

#guard rule.check sample
#guard !{rule with tests := []}.check sample
#guard !{rule with tests := [(.lt (.lit 0) (.scalar "minimum"),false)]}.check sample
#guard !{rule with demand := .lt (.scalar "minimum") (.arg 0)}.check sample
#guard !{rule with name := "absent"}.check sample

example : rule.blocked (ctx 8) := by
  simp [BranchGuard.blocked,Conjunction.follows,rule,ctx,DSL.Expr.eval,DSL.replace]
example : ¬rule.blocked (ctx 7) := by
  simp [BranchGuard.blocked,Conjunction.follows,rule,ctx,DSL.Expr.eval,DSL.replace]

#print axioms BranchGuard.reject

-- Extraction traverses both children. It never moves a condition before a
-- payment, a typed failure, or the branch that selects it.
private def prefixTest : DSL.Expr := .lt (.lit 0) (.arg 0)
private def demand : DSL.Service.Action := .rule ⟨[],.require prefixTest none⟩ none
private def paid : DSL.Service.Action := .send (.lit 3) (.lit 0)
private def typed : DSL.Service.Action := .rule ⟨[],.require prefixTest (some ⟨"no",[],[]⟩)⟩ none
private def fork : Body := .branch [demand] prefixTest checkEntry.body (.finish [demand] [])

#guard BranchGuard.collect [] checkEntry.body == [(rule.tests,rule.demand)]
#guard BranchGuard.collect [] fork == [([],prefixTest),
  ([(prefixTest,true)] ++ rule.tests,rule.demand), ([(prefixTest,false)],prefixTest)]
#guard BranchGuard.collect [] (.branch [demand,paid] prefixTest fork fork) == [([],prefixTest)]
#guard BranchGuard.collect [] (.finish [typed,demand] []) == []
#guard BranchGuard.collect [] (.branch [typed] prefixTest fork fork) == []
#guard BranchGuard.collect [] (.finish [demand,demand,paid,demand] []) ==
  [([],prefixTest),([],prefixTest)]
