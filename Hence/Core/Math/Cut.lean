import Hence.Core.Math.Solve
import Hence.Core.Math.Bisect
import Hence.Core.Math.Wide

/-!
Loop invariants that mention only the current state. A cut point of a program does not remember
where the loop started, so the invariant of a Newton loop is that `x` bounds every solution, and
the measure is computed from `x` itself.
-/
namespace Hence.Core.Math
open Poly Convex

/-- `x` is an upper bound of the solutions. -/
def Top (P : Nat → Prop) (x : Nat) : Prop := ∀ z, P z → z ≤ x

theorem Top.congr {P Q : Nat → Prop} {x : Nat} (h : Top P x) (e : ∀ z, P z ↔ Q z) : Top Q x :=
  fun z q => h z ((e z).mpr q)

/-- Exit of every search from above. -/
theorem Top.max {P : Nat → Prop} {x : Nat} (h : Top P x) (p : P x) : IsMax P x := ⟨p,h⟩

/-- The number after an upper bound is no solution. -/
theorem Top.next {P : Nat → Prop} {x : Nat} (h : Top P x) : ¬ P (x+1) := fun p => Nat.not_succ_le_self x (h _ p)

/-- Two searches for the greatest solution of the same condition end at the same number. -/
theorem Top.same {P : Nat → Prop} {x y : Nat} (h : Top P x) (k : Top P y) (p : P x) (q : P y) : x = y :=
  Nat.le_antisymm (k x p) (h y q)

namespace Newton
variable {f : Convex} {k K W R bits N x0 x d : Nat} {P : Nat → Prop}

/-- Rounds left at `x`, not counting the final test. -/
def left (f : Convex) (k K W x : Nat) : Nat := rank f k K W x x

/-- One round of `x := x-d`. -/
theorem top_round (form : ∀ x, P x ↔ f.Below x) (shape : Shape f k K W) (top : Top P x) (out : ¬ P x)
    {x' : Nat} (step : Round f W x x') : Top P x' ∧ left f k K W x' < left f k K W x := by
  obtain ⟨d,good,rfl⟩ := step
  have top' : ∀ z, f.Below z → z ≤ x := fun z b => top z ((form z).mpr b)
  have max := root_isMax shape.zero top'
  have b := body shape top' (top' _ max.1) (Nat.le_refl x) (mt (form x).mpr out) good
  have next : ∀ z, f.Below z → z ≤ x-d := fun z h => Nat.le_trans (max.2 z h) b.1
  refine ⟨fun z p => next z ((form z).mp p),?_⟩
  have e : f.root (x-d) = f.root x := (root_isMax shape.zero next).unique max
  have := b.2.2
  unfold left rank at *
  rwa [e]

/-- The start: a point outside the constraint with a solution `y` near it. -/
theorem top_start {y : Nat} (form : ∀ x, P x ↔ f.Below x) (shape : Shape f k K W) (out : ¬ P x0)
    (near : P y) (ratio : x0 ≤ R*(y+1)) (size : x0 < 2^bits) (count : covers k K W R bits N = true) :
    Top P x0 ∧ left f k K W x0 ≤ N+1 := by
  have top := top_of_above shape.zero (mt (form x0).mpr out)
  have le := (root_isMax shape.zero top).2 y ((form y).mp near)
  exact ⟨fun z p => top z ((form z).mp p),rank_start (bits := bits) (R := R)
    ⟨shape,top,Nat.le_trans ratio (Nat.mul_le_mul_left R (Nat.succ_le_succ le)),size,count⟩⟩

/-- A start that is less than `c` times too great: `x0` fails and `x0/c` does not. -/
theorem top_near {c : Nat} (form : ∀ x, P x ↔ f.Below x) (shape : Shape f k K W) (pos : 0 < c)
    (out : ¬ P x0) (near : P (x0/c)) (size : x0 < 2^bits) (count : covers k K W c bits N = true) :
    Top P x0 ∧ left f k K W x0 ≤ N+1 :=
  top_start form shape out near (Nat.le_of_lt (Nat.lt_mul_div_succ x0 pos)) size count

/-- The usual start: `x0` fails and `x0/2` does not. No bound on the solution is needed. -/
theorem top_half (form : ∀ x, P x ↔ f.Below x) (shape : Shape f k K W) (out : ¬ P x0)
    (near : P (x0/2)) (size : x0 < 2^bits) (count : covers k K W 2 bits N = true) :
    Top P x0 ∧ left f k K W x0 ≤ N+1 :=
  top_start form shape out near (by omega) size count

/-- The least solution of `P` is one above the greatest non-solution. -/
theorem least (form : ∀ x, ¬ P x ↔ f.Below x) (zero : eval f.p 0 ≤ f.c) (max : IsMax (fun x => ¬ P x) x) :
    IsMin P (x+1) :=
  (max.isMin fun a b le p => (form a).mpr (Convex.below_down zero a b le ((form b).mp p))).congr
    fun _ => Classical.not_not

theorem one_or (q : Nat) : max 1 q = q + EVM.flag (q = 0) := by
  unfold EVM.flag
  split
  · next h => subst h; rfl
  · rw [Nat.max_eq_right (Nat.pos_of_ne_zero (by assumption))]; rfl

/-- `x := x - q` for the floored quotient `q`, or one if it is zero. -/
theorem round_exact {G M : Nat} (form : ∀ x, P x ↔ f.Below x) (zero : eval f.p 0 ≤ f.c) (out : ¬ P x)
    (hG : G = f.gap x) (hM : M = f.slope x) : Round f W x (x - (G/M + EVM.flag (G/M = 0))) := by
  subst hG hM
  exact ⟨_,quotient_exact zero (mt (form x).mpr out),by rw [one_or]⟩

/-- The same with both operands divided by `2^s` first. -/
theorem round_scaled {G M : Nat} (s : Nat) (form : ∀ x, P x ↔ f.Below x) (zero : eval f.p 0 ≤ f.c)
    (out : ¬ P x) (hG : G = f.gap x) (hM : M = f.slope x) (large : W ≤ M/2^s) :
    Round f W x (x - (G/2^s/(M/2^s+1) + EVM.flag (G/2^s/(M/2^s+1) = 0))) := by
  subst hG hM
  exact ⟨_,quotient zero (mt (form x).mpr out) large,by rw [one_or]⟩

/-- The two updates for a value `x'` in any form. -/
theorem round_exact' {x' : Nat} (form : ∀ x, P x ↔ f.Below x) (zero : eval f.p 0 ≤ f.c) (out : ¬ P x)
    (h : x' = x - (f.gap x/f.slope x + EVM.flag (f.gap x/f.slope x = 0))) : Round f W x x' :=
  h ▸ round_exact form zero out rfl rfl
theorem round_by (s : Nat) {x' : Nat} (form : ∀ x, P x ↔ f.Below x) (zero : eval f.p 0 ≤ f.c)
    (out : ¬ P x) (large : W ≤ f.slope x/2^s)
    (h : x' = x - (f.gap x/2^s/(f.slope x/2^s+1) + EVM.flag (f.gap x/2^s/(f.slope x/2^s+1) = 0))) :
    Round f W x x' :=
  h ▸ round_scaled s form zero out rfl rfl large

/-- The step never exceeds the state, so its subtraction does not wrap. -/
theorem step_le (form : ∀ x, P x ↔ f.Below x) (zero : eval f.p 0 ≤ f.c) (out : ¬ P x) :
    f.gap x/f.slope x + EVM.flag (f.gap x/f.slope x = 0) ≤ x := by
  have o := mt (form x).mpr out
  have good : f.Good 1 x _ := quotient_exact zero o
  have r := Convex.reach zero o (z := 0) (by simpa [Convex.Below] using zero)
  have safe := good.safe
  rw [← one_or]
  have : (0+(max 1 (f.gap x/f.slope x)-1))*f.slope x < x*f.slope x := by rw [Nat.add_mul]; omega
  have := Nat.lt_of_mul_lt_mul_right this
  omega
theorem step_le_by (s : Nat) (form : ∀ x, P x ↔ f.Below x) (zero : eval f.p 0 ≤ f.c) (out : ¬ P x) :
    f.gap x/2^s/(f.slope x/2^s+1) + EVM.flag (f.gap x/2^s/(f.slope x/2^s+1) = 0) ≤ x := by
  have e := step_le form zero out
  rw [← one_or] at e ⊢
  have o := mt (form x).mpr out
  have pos := Convex.slope_pos zero o
  have : f.gap x/2^s/(f.slope x/2^s+1) ≤ f.gap x/f.slope x := by
    rw [Nat.div_div_eq_div_mul]
    apply Nat.div_le_div_left _ pos
    exact Nat.le_of_lt (Nat.lt_mul_div_succ _ (Nat.two_pow_pos s))
  omega

/-- The least solution from the greatest point of the complement. -/
theorem least_of (max : IsMax f.Below x) (zero : eval f.p 0 ≤ f.c) (form : ∀ z, ¬ P z ↔ f.Below z) :
    IsMin P (x+1) := least form zero (max.congr fun z => (form z).symm)

end Newton

/-! Search over the exponents: `e` stands for `0, 1, 2, 4, …`. -/
namespace Octave
variable {P : Nat → Prop} {lo hi mid E : Nat}

def point (e : Nat) : Nat := 2^e/2

/-- The invariant. The measure is `clog (hi-lo)`. -/
def Inv (P : Nat → Prop) (E lo hi : Nat) : Prop :=
  lo < hi ∧ hi ≤ E ∧ P (point lo) ∧ ¬ P (point hi)

theorem start (zero : P 0) (out : ¬ P (point E)) (pos : 0 < E) : Inv P E 0 E :=
  ⟨pos,Nat.le_refl E,zero,out⟩

theorem round [d : Decidable (P (point ((lo+hi)/2)))] (i : Inv P E lo hi) (wide : hi - lo ≠ 1) :
    Inv P E (if P (point ((lo+hi)/2)) then (lo+hi)/2 else lo) (if P (point ((lo+hi)/2)) then hi else (lo+hi)/2) ∧
    clog ((if P (point ((lo+hi)/2)) then hi else (lo+hi)/2) - (if P (point ((lo+hi)/2)) then (lo+hi)/2 else lo))
      < clog (hi-lo) := by
  obtain ⟨lt,le,p,q⟩ := i
  constructor
  · split
    · exact ⟨by omega,le,by assumption,q⟩
    · exact ⟨by omega,by omega,p,by assumption⟩
  · have := @Bisect.width (fun e => P (point e)) (fun e => Classical.propDecidable _) lo hi (by omega)
    unfold Bisect.next at this
    split at this <;> simp_all

theorem round' {l h : Nat} (i : Inv P E lo hi) (wide : hi - lo ≠ 1)
    (el : P (point ((lo+hi)/2)) → l = (lo+hi)/2) (el' : ¬ P (point ((lo+hi)/2)) → l = lo)
    (eh : P (point ((lo+hi)/2)) → h = hi) (eh' : ¬ P (point ((lo+hi)/2)) → h = (lo+hi)/2) :
    Inv P E l h ∧ clog (h-l) < clog (hi-lo) := by
  have r := @round P lo hi E (Classical.propDecidable _) i wide
  by_cases c : P (point ((lo+hi)/2))
  · simp only [c,ite_true] at r; rw [el c,eh c]; exact r
  · simp only [c,ite_false] at r; rw [el' c,eh' c]; exact r

theorem Inv.order (i : Inv P E lo hi) : lo < hi := i.1
theorem Inv.within (i : Inv P E lo hi) : hi ≤ E := i.2.1

/-- What the search leaves for the Newton loop. -/
theorem exit (i : Inv P E lo hi) (done : hi - lo = 1) : ¬ P (point hi) ∧ P (point hi / 2) := by
  obtain ⟨lt,_,p,q⟩ := i
  refine ⟨q,?_⟩
  have : hi = lo+1 := by omega
  subst this
  have : point (lo+1) / 2 = point lo := by
    unfold point; rw [Nat.pow_succ,Nat.mul_div_cancel _ (by decide)]
  rwa [this]

end Octave

/-! Bisection of an interval, with the same two results as `Bisect.loop`. -/
namespace Halving
variable {P : Nat → Prop} {lo hi H : Nat}

def Inv (P : Nat → Prop) (H lo hi : Nat) : Prop := lo < hi ∧ hi ≤ H ∧ P lo ∧ ¬ P hi

theorem Inv.order (i : Inv P H lo hi) : lo < hi := i.1
theorem Inv.within (i : Inv P H lo hi) : hi ≤ H := i.2.1

theorem start (zero : P 0) (out : ¬ P H) : Inv P H 0 H :=
  ⟨Nat.pos_of_ne_zero fun h => out (h ▸ zero),Nat.le_refl H,zero,out⟩

theorem round [d : Decidable (P ((lo+hi)/2))] (i : Inv P H lo hi) (wide : hi - lo ≠ 1) :
    Inv P H (if P ((lo+hi)/2) then (lo+hi)/2 else lo) (if P ((lo+hi)/2) then hi else (lo+hi)/2) ∧
    clog ((if P ((lo+hi)/2) then hi else (lo+hi)/2) - (if P ((lo+hi)/2) then (lo+hi)/2 else lo))
      < clog (hi-lo) := by
  obtain ⟨lt,le,p,q⟩ := i
  constructor
  · split
    · exact ⟨by omega,le,by assumption,q⟩
    · exact ⟨by omega,by omega,p,by assumption⟩
  · have := @Bisect.width P (fun e => Classical.propDecidable _) lo hi (by omega)
    unfold Bisect.next at this
    split at this <;> simp_all

theorem round' {l h : Nat} (i : Inv P H lo hi) (wide : hi - lo ≠ 1)
    (el : P ((lo+hi)/2) → l = (lo+hi)/2) (el' : ¬ P ((lo+hi)/2) → l = lo)
    (eh : P ((lo+hi)/2) → h = hi) (eh' : ¬ P ((lo+hi)/2) → h = (lo+hi)/2) :
    Inv P H l h ∧ clog (h-l) < clog (hi-lo) := by
  have r := @round P lo hi H (Classical.propDecidable _) i wide
  by_cases c : P ((lo+hi)/2)
  · simp only [c,ite_true] at r; rw [el c,eh c]; exact r
  · simp only [c,ite_false] at r; rw [el' c,eh' c]; exact r

theorem exit (down : Down P) (i : Inv P H lo hi) (done : hi - lo = 1) :
    IsMax P lo ∧ IsMin (fun x => ¬ P x) hi := by
  obtain ⟨lt,_,p,q⟩ := i
  have : hi = lo+1 := by omega
  subst this
  have max : IsMax P lo := ⟨p,fun z h => by
    apply Classical.byContradiction
    intro gt
    exact q (down _ _ (by omega) h)⟩
  exact ⟨max,max.isMin down⟩

end Halving
end Hence.Core.Math
