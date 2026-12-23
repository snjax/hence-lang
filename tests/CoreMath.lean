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

namespace Hence.Core.Math.Tests
/-! Round bounds quoted for StableSwap. The first group starts within a factor of two, the second
at any sum below `2^114`. One final round is added by the solver theorems. -/
example : covers 3 2 (2^64) 2 128 11 = true := by decide +kernel
example : covers 4 3 (2^64) 2 128 13 = true := by decide +kernel
example : covers 5 4 (2^64) 2 128 16 = true := by decide +kernel
example : covers 2 2 (2^64) 2 128 10 = true := by decide +kernel
example : covers 3 2 (2^64) (2^114) 114 200 = true := by decide +kernel
example : covers 4 3 (2^64) (2^114) 114 281 = true := by decide +kernel
example : covers 5 4 (2^64) (2^114) 114 360 = true := by decide +kernel

set_option exponentiation.threshold 1024
/-- Word sizes: with `a < 2^22` two words hold every value of the exit test up to these sums. -/
example {S a : Nat} (ha : a < 2^22) (hS : S < 2^122) : (a+1)*S^4 < 2^512 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul ha (Nat.pow_le_pow_left (Nat.le_of_lt hS) 4)) (by decide)
example {S a : Nat} (ha : a < 2^22) (hS : S < 2^98) : (a+1)*S^5 < 2^512 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_le_of_lt ha (Nat.pow_lt_pow_left hS (by decide)) (by decide))
    (by decide)
/-- Beyond them two words are not enough although the answer is a word: three equal reserves of
    `2^130` have the level `3*2^130`, and the test needs its fourth power. -/
example : Stable.Curve 1 3 (3*2^130) (27*(2^130*2^130*2^130)) (3*2^130) ∧
    3*2^130 < 2^256 ∧ 2^512 < (3*2^130)^4 := by unfold Stable.Curve; decide
/-- A reserve can be too large for a word: two others of one unit at the level `2^140`. -/
example : ∀ y, y < 2^256 → ¬ Stable.Curve 1 3 (2+y) (27*y) (2^140) := by
  intro y h c
  unfold Stable.Curve at c
  have e : 27*y*y ≤ 27*2^256*2^256 := Nat.mul_le_mul (by omega) (Nat.le_of_lt h)
  have : (2^140)^4 ≤ 27*y*y + 54*y := by grind
  have big : (2:Nat)^560 = (2^140)^4 := by decide
  omega
end Hence.Core.Math.Tests

/-! The two choices of examples/core/Exchange.hence: the level rounded up and the final balance.
`x`, `y`, `z` are the normalized balances and `A` the stored amplification. -/
namespace Hence.Core.Math.Tests
open Poly Newton
section
variable {A D x y z : Nat}

def Level (A x y z D : Nat) : Prop :=
  (3*A*(x+y+z)+D)*(27*(x*y*z)) ≤ D^4 + 3*A*D*(27*(x*y*z))
def Balance (A x z D y : Nat) : Prop :=
  D^4 + 3*A*D*(27*(x*y*z)) ≤ (3*A*(x+y+z)+D)*(27*(x*y*z))

/-- The sum is a start for `D`. No probe is needed, `N` covers every admitted input. -/
example (hA : 0 < A) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (cx : x ≤ 10^30) (cy : y ≤ 10^30) (cz : z ≤ 10^30) :
    ∃ f, Nonempty (Loop (fun d => ¬ Level A x y z d) (Round f (2^64))
      (fun d => IsMin (Level A x y z) (d+1)) (x+y+z) 253) := by
  have form : ∀ d, ¬ (3*A*(x+y+z)+d)*(27*(x*y*z)) ≤ d^4 + 3*A*d*(27*(x*y*z)) ↔
      Convex.Below ?f d := by convex_form
  have start : Level A x y z (x+y+z) := by
    have := mean [x,y,z]
    simp only [product,total,List.length,List.foldr] at this
    have := Stable.above_sum (a := 3*A) (n := 3) (S := x+y+z) (Q := 27*(x*y*z)) (by grind)
    exact this
  have none : ¬ Level A x y z 0 := by
    have : 0 < 3*A*(x+y+z)*(27*(x*y*z)) := by nat_positive
    unfold Level; simp only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero]; omega
  exact ⟨_,⟨minimum (k := 4) (K := 3) (R := 2^102) (bits := 102) (N := 252) (y := 0) form
    (by convex_shape) start ⟨none,by omega⟩ (by omega) (by decide +kernel)⟩⟩

/-- If the old balance passes the test it is a start for `y`. -/
example (hD : 0 < D) (cy : y ≤ 10^30) (pass : Balance A x z D y) :
    ∃ f, Nonempty (Loop (fun v => ¬ Balance A x z D v) (Round f (2^64))
      (fun v => IsMin (Balance A x z D) (v+1)) y 106) := by
  have form : ∀ v, ¬ D^4 + 3*A*D*(27*(x*v*z)) ≤ (3*A*(x+v+z)+D)*(27*(x*v*z)) ↔
      Convex.Below ?f v := by convex_form
  have none : ¬ Balance A x z D 0 := by
    have : 0 < D^4 := by nat_positive
    unfold Balance; simp; omega
  exact ⟨_,⟨minimum (k := 2) (K := 2) (R := 2^100) (bits := 100) (N := 105) (y := 0) form
    (by convex_shape) pass ⟨none,by omega⟩ (by omega) (by decide +kernel)⟩⟩

/-- If it fails, every solution exceeds it and `x[j] - y` is undefined. -/
example (hD : 0 < D) (fail : ¬ Balance A x z D y) : ∀ v, Balance A x z D v → y < v := by
  have form : ∀ v, ¬ D^4 + 3*A*D*(27*(x*v*z)) ≤ (3*A*(x+v+z)+D)*(27*(x*v*z)) ↔
      Convex.Below ?f v := by convex_form
  have shape : Shape ?f 2 2 1 := by convex_shape
  exact beyond form shape.zero fail

/-- The old balance, `D` and their maximum are not starts in general. -/
example : IsMin (Level 1 1 7 1) 8 ∧ ¬ Balance 1 1 1 8 7 ∧ ¬ Balance 1 1 1 8 8 := by
  refine ⟨⟨by unfold Level; decide,fun d h => Nat.le_of_not_lt fun lt => ?_⟩,
    by unfold Balance; decide,by unfold Balance; decide⟩
  have : ∀ d < 8, ¬ Level 1 1 7 1 d := by unfold Level; decide
  exact this d lt h
/-- Every factor of the two product tests fits a word on this domain. -/
example : 27*(10^30*10^30) < 2^256 ∧ (3*10^30)*(3*10^30) < 2^256 ∧
    10^30*(3*10^6*(3*10^30)+3*10^30) < 2^256 := by decide
end
end Hence.Core.Math.Tests
