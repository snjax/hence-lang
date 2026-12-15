import FormalEVM.IR.Auto.ProjectionWidths
import FormalEVM.DSL.Fixed.Read
import FormalEVM.DSL.Fixed.Property
import FormalEVM.IR.Auto.Inference
import Lean.Elab.Tactic.ElabTerm

/-! Prove preservation of the physical and public ABI widths from the entire
Fixed API. The endpoint argument types and successful guards supply the bounds.
No hints from the code generator or storage layout assumptions are accepted. -/
namespace FormalEVM.IR.Auto.Batch
open DSL.Fixed EVM Lean Elab Tactic

-- Normalize just the list spine. Mixed APIs can splice a generated group
-- between two user-defined batches, so unfolding one constant may expose
-- an append/take/drop expression rather than a list of endpoints.
private def endpointList {σ} (xs : List (Endpoint σ)) := xs

private def normalizeAPI : TacticM Unit := do
  let goal ← instantiateMVars (← getMainTarget)
  unless goal.isAppOfArity ``DSL.Fixed.Stable 3 do
    throwError "expected a DSL.Fixed.Stable goal"
  let endpoints ← Inference.elements goal.appArg!
  let ty ← Meta.whnf (← Meta.inferType goal.appArg!)
  let table ← Meta.mkListLit ty.appArg! endpoints.toList
  let ds ← Meta.mkAppM ``endpointList #[table]
  replaceMainGoal [← (← getMainGoal).change (mkApp goal.appFn! ds)]

/-- Word widths cover all physical slots, including fields without getters. -/
elab "verify_slot_bounds " slots:ident " using " "[" rules:term,* "]" : tactic => withMainContext do
  let extra := rules.getElems
  normalizeAPI
  evalTactic (← `(tactic| verify_bounds endpointList with
    [FrameProof.Words, $slots:ident, List.forall_mem_cons, List.not_mem_nil, false_implies,
      modulus, Field.Denote, Atom.Denote] using [readWord.bound, $[$extra],*] finish (
    repeat' apply And.intro
    all_goals first | assumption | exact True.intro | omega)))

macro "verify_slot_bounds " slots:ident : tactic =>
  `(tactic| verify_slot_bounds $slots:ident using [])

-- The width-only rules don't retain the value relationship required for a
-- conservation invariant. Exact operations avoid requiring word bounds
-- on private fields in a proof about just the public ABI. The separate
-- verify_slot_bounds check still proves physical word bounds.
private def arithmetic : TacticM (TSyntax `tactic) :=
  `(tactic| derive_with [readWord.bound, Optional.exactAdd, Optional.exactSub, Property.exactMul, Property.exactDiv])

/-- Check narrower ABI fields for every successful state transition. The
optional definitions unfold the invariant wrapper and record accessors. -/
elab "verify_field_bounds " fields:ident " with " "[" rules:ident,* "]" : tactic =>
    withMainContext do
  normalizeAPI
  evalTactic (← `(tactic| verify_bounds_by endpointList with
    [Surface.Narrow, $fields:ident, Surface.scalar, Surface.array, Atom.accepts,
      List.forall_mem_cons, List.not_mem_nil, false_implies, List.range_succ,
      List.range_zero, List.cons_append, List.nil_append, Option.getD, Field.Denote, Atom.Denote,
      decide_eq_true_eq, $[$rules:ident],*] using $(← arithmetic) finish (
    try simp [-List.mem_range, List.range_succ] at *
    repeat' apply And.intro
    all_goals first | assumption | exact True.intro | omega)))

/-- The residual arithmetic tactic is supplied by the verification policy.
It runs after exposing the source precondition, guard and resulting record. -/
elab "verify_state_invariant " rule:ident " finish " close:tacticSeq : tactic =>
    withMainContext do
  normalizeAPI
  evalTactic (← `(tactic| verify_bounds_by endpointList with
    [$rule:ident, Field.Denote, Atom.Denote] using $(← arithmetic) finish (
    repeat' apply And.intro
    all_goals first | assumption | exact True.intro | ($close:tacticSeq))))

end FormalEVM.IR.Auto.Batch
