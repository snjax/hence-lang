import Hence.Core.Math.Basic

/-!
Compare two ways of evaluating one constraint. `nat_ring` proves `=`, `≤`, `<` and
equivalences of comparisons over `Nat` when both sides have the same difference as
polynomials over the integers. Truncated differences `u - v` may occur anywhere if
`v ≤ u` is in the context or linear.
-/
namespace Hence.Core.Math.Ring

theorem le_iff_le {a b c d : Nat} (h : (a:Int) - b = c - d) : a ≤ b ↔ c ≤ d := by omega
theorem lt_iff_lt {a b c d : Nat} (h : (a:Int) - b = c - d) : a < b ↔ c < d := by omega
theorem lt_iff_not_le {a b c d : Nat} (h : (a:Int) - b = c - d) : b < a ↔ ¬ c ≤ d := by omega
theorem not_le_iff_lt {a b c d : Nat} (h : (a:Int) - b = c - d) : ¬ a ≤ b ↔ d < c := by omega
theorem sub_eq_sub {a b c d : Nat} (h : (a:Int) - b = c - d) : a - b = c - d := by omega
theorem eq_of_int {a b : Nat} (h : (a:Int) = b) : a = b := by omega
theorem le_of_int {a b : Nat} (h : (a:Int) = b) : a ≤ b := by omega

/-- Move casts to the leaves, using `v ≤ u` for each difference, and compare polynomials. -/
macro "nat_ring_int" : tactic => `(tactic|
  (simp (discharger := first | assumption | omega) only [Int.natCast_add,Int.natCast_mul,
     Int.natCast_pow,Int.ofNat_sub,Int.cast_ofNat_Int,Int.natCast_one,Int.natCast_zero]
   try grind))

macro "nat_ring" : tactic => `(tactic| first
  | (refine le_iff_le ?_; nat_ring_int; done)
  | (refine lt_iff_lt ?_; nat_ring_int; done)
  | (refine lt_iff_not_le ?_; nat_ring_int; done)
  | (refine not_le_iff_lt ?_; nat_ring_int; done)
  | (refine sub_eq_sub ?_; nat_ring_int; done)
  | (refine eq_of_int ?_; nat_ring_int; done)
  | (refine le_of_int ?_; nat_ring_int; done))

end Hence.Core.Math.Ring
