import Hence.IR.Auto.EventReplay

namespace GuardLimits

structure Caps where
  upper : Nat
  lower : Nat

def limits : Caps := ⟨3000000, 16⟩

example : ∀ x : Nat, (x ≤ limits.upper ∧ limits.lower < x) = (x ≤ 3000000 ∧ 16 < x) := by
  reduce_guard_limits
  all_goals intros; trivial

example (cap : Nat) : ∀ x : Nat, (x ≥ cap ∧ x > limits.lower) = (x ≥ cap ∧ x > 16) := by
  reduce_guard_limits
  all_goals intros; trivial

example : ¬ ∀ x : Nat, (x ≤ limits.upper) = (x ≤ 3000001) := by
  reduce_guard_limits
  intro claim
  have := claim 3000001
  simp at this

end GuardLimits
