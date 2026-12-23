import Hence.Core.Math.Reify
import Hence.Core.Math.Bisect
import Hence.Core.Math.Stable

/-! Unrelated families through the same solver theorem. No case has its own lemma. A case fixes the
constraint, the degree `k`, the error order `K` and the number of rounds `N`. -/
namespace Hence.Core.Math.Tests
open Poly Newton

/-- A maximum exists within the round bound, for a start with `x0/2` feasible. -/
def Max (P : Nat → Prop) (k K N : Nat) : Prop :=
  ∀ x0, (∀ z, P z → z ≤ x0) → P (x0/2) → x0 < 2^128 →
    ∃ f, Nonempty (Loop P (Round f (2^64)) (IsMax P) x0 (N+1)) ∧ 0 < k+K
def Min (P : Nat → Prop) (k K N : Nat) : Prop :=
  ∀ x0, P x0 → ¬ P (x0/2) → x0 < 2^128 →
    ∃ f, Nonempty (Loop (fun x => ¬ P x) (Round f (2^64)) (fun x => IsMin P (x+1)) x0 (N+1)) ∧ 0 < k+K

macro "solve_max" k:num K:num : tactic => `(tactic|
  (intro x0 top half size
   exact ⟨_,⟨maximum (k := $k) (K := $K) (R := 2) (bits := 128) (by convex_form) (by convex_shape) top
     ⟨half,by omega⟩ size (by decide +kernel)⟩,by decide⟩))
macro "solve_min" k:num K:num : tactic => `(tactic|
  (intro x0 start half size
   exact ⟨_,⟨minimum (k := $k) (K := $K) (R := 2) (bits := 128) (by convex_form) (by convex_shape) start
     ⟨half,by omega⟩ size (by decide +kernel)⟩,by decide⟩))

section
variable {a c d k n x y z w : Nat}

/-- Square and cube roots. -/
example : Max (fun r => r*r ≤ n) 2 1 9 := by solve_max 2 1
example : Max (fun r => r^3 ≤ n) 3 2 11 := by solve_max 3 2
/-- Constant product, exact output. -/
example (hk : 0 < k) : Min (fun y => k ≤ x*y) 1 0 127 := by solve_min 1 0
/-- StableSwap level for two, three and four coins, symbolic amplification. -/
example (ha : 0 < a) : Max (fun d => d^3 + a*(4*x*y)*d ≤ (a*(x+y)+d)*(4*x*y)) 3 2 11 := by
  solve_max 3 2
example (ha : 0 < a) :
    Max (fun d => d^4 + a*(27*x*y*z)*d ≤ (a*(x+y+z)+d)*(27*x*y*z)) 4 3 13 := by solve_max 4 3
example (ha : 0 < a) :
    Max (fun d => d^5 + a*(256*x*y*z*w)*d ≤ (a*(x+y+z+w)+d)*(256*x*y*z*w)) 5 4 16 := by
  solve_max 5 4
/-- StableSwap reserve. -/
example (hd : 0 < d) : Min (fun y => d^3 + a*(4*x*y)*d ≤ (a*(x+y)+d)*(4*x*y)) 2 2 10 := by
  solve_min 2 2
example (hd : 0 < d) :
    Min (fun y => d^4 + a*(27*x*y*z)*d ≤ (a*(x+y+z)+d)*(27*x*y*z)) 2 2 10 := by solve_min 2 2
example (hd : 0 < d) :
    Min (fun y => d^5 + a*(256*x*y*z*w)*d ≤ (a*(x+y+z+w)+d)*(256*x*y*z*w)) 2 2 10 := by
  solve_min 2 2
/-- An 80/20 weighted pool. -/
example (hk : 0 < k) : Min (fun y => k ≤ x*y^4) 4 3 13 := by solve_min 4 3
/-- The cubic invariant `x^3*y + x*y^3`. -/
example (hk : 0 < k) : Min (fun y => k ≤ x^3*y + x*y^3) 3 2 11 := by solve_min 3 2
end
end Hence.Core.Math.Tests
