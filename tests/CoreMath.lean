import Hence.Core.Math.Reify
import Hence.Core.Math.Bisect
import Hence.Core.Math.Stable
import Hence.Core.Math.Ring
import Hence.Core.Math.Rounding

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

namespace Hence.Core.Math.Tests
open Poly Newton Rounding Ring

/-- The Babylonian step is the classical update for `x^2 ≤ n`. -/
example {n x : Nat} (pos : 0 < x) (above : ¬ x*x ≤ n) :
    Convex.Good ⟨[0,0,1],0,n⟩ (2^64) x (x-(x+n/x)/2) := by
  have form : ¬ Convex.Below ⟨[0,0,1],0,n⟩ x := by simpa [Convex.Below,eval] using above
  have e := Nat.div_add_mod n x
  have r := Nat.mod_lt n pos
  have g : Convex.gap ⟨[0,0,1],0,n⟩ x = x*x-n := by simp [Convex.gap,eval]
  have s : Convex.slope ⟨[0,0,1],0,n⟩ x = 2*x := by simp [Convex.slope,eval,deriv]; omega
  have split : (x+n/x)/2*2 = x+n/x ∨ (x+n/x)/2*2+1 = x+n/x := by omega
  apply classical (by simp [eval]) form <;> rw [g,s] <;> generalize (x+n/x)/2 = v at * <;>
    generalize n/x = q at * <;> generalize n%x = m at * <;> obtain h | h := split
  all_goals
    have h' := congrArg (x * ·) h
    grind

section
variable {a x y z w d : Nat}
/-- Exit tests as single products of two words, against the constraint of the specification. -/
example (h : d ≤ x+y) : (d*d)*d ≤ (4*x*y)*(a*(x+y-d)+d) ↔
    d^3 + a*(4*x*y)*d ≤ (a*(x+y)+d)*(4*x*y) := by nat_ring
example (h : d ≤ x+y+z) : (d*d)*(d*d) ≤ (27*x*y)*(z*(a*(x+y+z-d)+d)) ↔
    d^4 + a*(27*x*y*z)*d ≤ (a*(x+y+z)+d)*(27*x*y*z) := by nat_ring
example (h : d ≤ x+y+z+w) : (d*d)*(d*d)*d ≤ (256*x*y)*(z*w*(a*(x+y+z+w-d)+d)) ↔
    d^5 + a*(256*x*y*z*w)*d ≤ (a*(x+y+z+w)+d)*(256*x*y*z*w) := by nat_ring
example (h : a*d ≤ a*(x+z+y)+d) : (d*d)*(d*d) ≤ (27*x*z)*(y*(a*(x+z+y)+d-a*d)) ↔
    d^4 + a*(27*x*y*z)*d ≤ (a*(x+y+z)+d)*(27*x*y*z) := by nat_ring
/-- A false comparison is rejected. -/
example : True := by
  fail_if_success (have : x*x ≤ y ↔ x*x ≤ y+1 := by nat_ring)
  trivial
end
end Hence.Core.Math.Tests

/-- The complete loop for three coins: quotient body, exact exit and round bound together. -/
example {a x y z x0 : Nat} (ha : 0 < a) (size : x0 < 2^128)
    (top : ∀ d, d^4 + a*(27*x*y*z)*d ≤ (a*(x+y+z)+d)*(27*x*y*z) → d ≤ x0)
    (half : (x0/2)^4 + a*(27*x*y*z)*(x0/2) ≤ (a*(x+y+z)+x0/2)*(27*x*y*z)) :
    ∃ f : Hence.Core.Math.Convex, ∃ n d, n ≤ 15 ∧
      d = Nat.repeat (fun d => d - max 1 (f.gap d / f.slope d)) n x0 ∧
      Hence.Core.Math.IsMax (fun d => d^4 + a*(27*x*y*z)*d ≤ (a*(x+y+z)+d)*(27*x*y*z)) d := by
  open Hence.Core.Math Newton Poly in
  have form : ∀ d, d^4 + a*(27*x*y*z)*d ≤ (a*(x+y+z)+d)*(27*x*y*z) ↔ Convex.Below ?f d := by
    convex_form
  open Hence.Core.Math Newton Poly in
  have shape : Shape ?f 4 3 (2^64) := by convex_shape
  let l := Hence.Core.Math.Newton.maximum (N := 14) (R := 2) (bits := 128) form shape top
    ⟨half,by omega⟩ size (by decide +kernel)
  obtain ⟨n,d,le,eq,_,post⟩ := l.terminates _ fun d _ out =>
    ⟨_,Hence.Core.Math.Newton.quotient_exact shape.zero (mt (form d).mpr out),rfl⟩
  exact ⟨_,n,d,le,eq,post⟩

namespace Hence.Core.Math.Tests
open Ring
/-- The sum of the reserves as a start, from the mean inequality. -/
example {a x y z : Nat} (ha : 0 < a) :
    ∀ d, d^4 + a*(27*x*y*z)*d ≤ (a*(x+y+z)+d)*(27*x*y*z) → d ≤ x+y+z := by
  have amgm : 27*x*y*z ≤ (x+y+z)^3 := by
    have := mean [x,y,z]
    simp only [product,total,List.length,List.foldr] at this
    grind
  exact fun d h => Stable.level_top ha (n := 3) (by decide) amgm d ((Stable.level_iff ha (by decide)).mpr h)
example {a x y : Nat} (ha : 0 < a) :
    ∀ d, d^3 + a*(4*x*y)*d ≤ (a*(x+y)+d)*(4*x*y) → d ≤ x+y := by
  have amgm : 4*x*y ≤ (x+y)^2 := by
    have := mean [x,y]
    simp only [product,total,List.length,List.foldr] at this
    grind
  exact fun d h => Stable.level_top ha (n := 2) (by decide) amgm d ((Stable.level_iff ha (by decide)).mpr h)
end Hence.Core.Math.Tests
