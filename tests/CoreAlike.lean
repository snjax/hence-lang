import Hence.Core.Exec.Alike

/-! Cases of a callee that say the same for the caller are proved once, and no others. -/
namespace Hence.Core.Verify.Tests
open Lean Meta Elab Tactic

/-- Splits the disjunction `h`, removes it as `learn` does, and expects this number of cases to be left. Then every
case is closed by `omega`, so the proofs of the cases that were put together are checked by the kernel. -/
elab "cases_left" h:ident n:num : tactic => withMainContext do
  let base ← getMainGoal
  let h ← getFVarId h
  let rec ways (g : MVarId) (h : FVarId) (fuel : Nat) : MetaM (List MVarId) := do
    let t ← g.withContext do whnfR (← instantiateMVars (← h.getType))
    match fuel with
    | 0 => return [g]
    | fuel+1 =>
      if t.isAppOf ``Or || t.isAppOf ``And || t.isAppOf ``Exists then
        let gs ← g.cases h
        return (← gs.toList.mapM fun c => do
          c.fields.foldlM (init := [c.mvarId]) fun gs f => do
            if !f.isFVar then return gs
            return (← gs.mapM fun g => do
              let t ← g.withContext do whnfR (← instantiateMVars (← f.fvarId!.getType))
              if t.isAppOf ``Or || t.isAppOf ``And || t.isAppOf ``Exists then ways g f.fvarId! fuel else return [g]).flatten).flatten
      else return [g]
  let gs ← ways base h 8
  let left ← alike base gs
  unless left.length = n.getNat do throwError "{left.length} of {gs.length} cases are left"
  setGoals left
  evalTactic (← `(tactic| all_goals omega))

variable (a b : Nat) (key : Nat)

-- The allowance is unlimited or not, and the amount arrives in both cases.
example (small : a ≤ 7) (h : (∃ w : Nat → Nat, w key = 5 ∧ b = a+1) ∨ (∃ w : Nat → Nat, ¬w key = 5 ∧ b = a+1)) : b ≤ 8 := by
  cases_left h 1
-- Two unknowns of the callee with a relation of their own.
example (small : a ≤ 7) (h : (∃ x y : Nat, x < y ∧ y ≤ 3 ∧ b = a+1) ∨ (∃ x : Nat, x = 0 ∧ b = a+1)) : b ≤ 8 := by cases_left h 1
-- The cases say something else about the caller's number.
example (h : (∃ w : Nat → Nat, w key = 5 ∧ b = 1) ∨ (∃ w : Nat → Nat, ¬w key = 5 ∧ b = 2)) : b ≤ 2 := by cases_left h 2
-- An unknown of the callee bounds the caller's number, directly or by another one.
example (h : (∃ x : Nat, x ≤ 3 ∧ b ≤ x) ∨ (∃ x : Nat, x ≤ 4 ∧ b ≤ x)) : b ≤ 4 := by cases_left h 2
example (h : (∃ x y : Nat, x ≤ 3 ∧ y ≤ x ∧ b ≤ y) ∨ (∃ x y : Nat, x ≤ 4 ∧ y ≤ x ∧ b ≤ y)) : b ≤ 4 := by cases_left h 2
-- The entry of a table of the callee is an amount of the caller.
example (h : (∃ w : Nat → Nat, w key ≤ 3 ∧ b ≤ w key) ∨ (∃ w : Nat → Nat, w key ≤ 4 ∧ b ≤ w key)) : b ≤ 4 := by cases_left h 2
-- Two of three cases are the same.
example (h : (∃ x : Nat, x = 1 ∧ b = 1) ∨ (∃ x : Nat, x = 2 ∧ b = 1) ∨ b = 2) : b ≤ 2 := by cases_left h 2

end Hence.Core.Verify.Tests
