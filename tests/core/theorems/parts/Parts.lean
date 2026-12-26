import Hence.Theory
open Hence.Core Hence.Core.Spec
hence_import Part from "../Part.hence"
/-- The invariant adds up the units of one pool, and a theorem can use it. -/
theorem units_le (h : Life Part.spec) (p who : Nat) (pool : p < 2^256) (person : who < 2^160) : h.now.units p who ≤ h.now.Pool_total p :=
  (h.valid.2.2 p pool).member who person
/-- False after one call. The search cannot evaluate such an invariant, so it has to say so. -/
theorem stays_empty (h : Life Part.spec) : h.now.Pool_total 1 = 0 := by sorry
