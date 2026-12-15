import FormalEVM.IR.Auto.ProjectionWidths
import FormalEVM.DSL.Fixed.Bounds
import Lean.Elab.Tactic.ElabTerm

/-! Prove preservation of the physical and public ABI widths from the entire
Fixed API. The endpoint argument types and successful guards supply the bounds.
No hints from the code generator or storage layout assumptions are accepted. -/
namespace FormalEVM.IR.Auto.Batch
open DSL.Fixed EVM Lean Elab Tactic

private def stableTable : TacticM Ident := do
  let goal ← instantiateMVars (← getMainTarget)
  unless goal.isAppOfArity ``DSL.Fixed.Stable 3 do
    throwError "expected a DSL.Fixed.Stable goal"
  let some table := goal.appArg!.constName? |
    throwError "expected a named Fixed API"
  pure (mkIdent (Name.append `_root_ table))

/-- Word widths cover all physical slots, including fields without getters. -/
elab "verify_slot_bounds " slots:ident : tactic => withMainContext do
  let table ← stableTable
  evalTactic (← `(tactic| verify_bounds $table:ident with
    [FrameProof.Words, $slots:ident, List.forall_mem_cons, List.not_mem_nil, false_implies,
      modulus, Field.Denote, Atom.Denote] using [] finish (
    repeat' apply And.intro
    all_goals first | assumption | exact True.intro | omega)))

/-- Check narrower ABI fields for every successful state transition. The
optional definitions unfold the invariant wrapper and record accessors. -/
elab "verify_field_bounds " fields:ident " with " "[" rules:ident,* "]" : tactic =>
    withMainContext do
  let table ← stableTable
  evalTactic (← `(tactic| verify_bounds $table:ident with
    [Surface.Narrow, $fields:ident, Surface.scalar, Surface.array, Atom.accepts,
      List.forall_mem_cons, List.not_mem_nil, false_implies, List.range_succ,
      List.range_zero, List.cons_append, List.nil_append, Option.getD, Field.Denote, Atom.Denote,
      decide_eq_true_eq, $[$rules:ident],*] using [] finish (
    try simp [-List.mem_range, List.range_succ] at *
    repeat' apply And.intro
    all_goals first | assumption | exact True.intro | omega)))

end FormalEVM.IR.Auto.Batch
