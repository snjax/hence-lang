import Hence.Core.Math.Basic

/-! Bisection and bounded correction for predicates that hold on an initial interval. -/
namespace Hence.Core.Math

/-- Halvings until the width is at most one. -/
def clog (w : Nat) : Nat := if w ≤ 1 then 0 else (w-1).log2 + 1

theorem clog_le {w n : Nat} : clog w ≤ n ↔ w ≤ 2^n := by
  unfold clog
  have := Nat.two_pow_pos n
  split
  · omega
  · rw [Nat.succ_le_iff,Nat.log2_lt (by omega)]
    omega

theorem clog_of (w n : Nat) (h : w ≤ 2^n) : clog w ≤ n := clog_le.mpr h

/-- Whatever a round halves, rounded up, needs one round less. -/
theorem clog_half (v w : Nat) (half : 2*v ≤ w+1) (more : 2 ≤ w) : clog v < clog w := by
  have top := (clog_le (w := w)).mp (Nat.le_refl _)
  have pos : clog w ≠ 0 := fun z => by rw [z] at top; omega
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero pos
  rw [e] at top ⊢
  exact Nat.lt_succ_of_le (clog_le.mpr (by rw [Nat.pow_succ] at top; omega))

namespace Bisect
variable {P : Nat → Prop} [DecidablePred P]

/-- The state is `(lo,hi)` with `P lo` and `¬ P hi`. -/
def next (P : Nat → Prop) [DecidablePred P] (s : Nat × Nat) : Nat × Nat :=
  if P ((s.1+s.2)/2) then ((s.1+s.2)/2,s.2) else (s.1,(s.1+s.2)/2)

theorem width {lo hi : Nat} (wide : ¬ hi ≤ lo+1) :
    clog ((next P (lo,hi)).2 - (next P (lo,hi)).1) < clog (hi-lo) := by
  have h := (clog_le (w := hi-lo)).mp (Nat.le_refl _)
  have pos : clog (hi-lo) ≠ 0 := fun z => by
    have := (clog_le (w := hi-lo) (n := 0)).mp (by omega)
    omega
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero pos
  rw [e] at h ⊢
  refine Nat.lt_succ_of_le (clog_le.mpr ?_)
  rw [Nat.pow_succ] at h
  unfold next
  split <;> dsimp only <;> omega

/-- At exit `lo` is the maximum inside and `hi` the minimum outside. `N` is the
    base-two logarithm of the range, rounded up. -/
def loop (down : Down P) {lo hi N : Nat} (left : P lo) (right : ¬ P hi) (count : hi-lo ≤ 2^N) :
    Loop (fun s : Nat × Nat => s.2 ≤ s.1+1) (fun s s' => s' = next P s)
      (fun s => IsMax P s.1 ∧ IsMin (fun x => ¬ P x) s.2) (lo,hi) N where
  inv s := lo ≤ s.1 ∧ s.2 ≤ hi ∧ P s.1 ∧ ¬ P s.2
  rank s := clog (s.2-s.1)
  init := ⟨Nat.le_refl _,Nat.le_refl _,left,right⟩
  bound := clog_le.mpr count
  keep s s' i wide step := by
    subst step
    unfold next
    split
    · exact ⟨by dsimp only; omega,i.2.1,by assumption,i.2.2.2⟩
    · exact ⟨i.1,by dsimp only; omega,i.2.2.1,by assumption⟩
  drop s s' _ wide step := by subst step; exact width wide
  exit s i done := by
    have max : IsMax P s.1 := ⟨i.2.2.1,fun z p => by
      apply Classical.byContradiction
      intro lt
      exact i.2.2.2 (down s.2 z (by omega) p)⟩
    have : s.2 = s.1+1 := by
      have : s.1 < s.2 := Nat.lt_of_not_le fun le => i.2.2.2 (down _ _ le i.2.2.1)
      omega
    exact ⟨max,this ▸ max.isMin down⟩

/-- Bisection on the exponent finds a start within a factor of two of any maximum. -/
theorem octave {P : Nat → Prop} (down : Down P) {e t : Nat}
    (h : IsMax (fun e => P (2^e)) e) (root : IsMax P t) :
    (∀ z, P z → z ≤ 2^(e+1)) ∧ 2^(e+1) ≤ 2*(t+1) := by
  constructor
  · intro z p
    apply Classical.byContradiction
    intro lt
    have := h.2 (e+1) (down _ z (by omega) p)
    omega
  · have := root.2 _ h.1
    rw [Nat.pow_succ]
    omega

omit [DecidablePred P] in
theorem octave_down (down : Down P) : Down fun e => P (2^e) :=
  fun _ _ le p => down _ _ (Nat.pow_le_pow_right (by decide) le) p

end Bisect

namespace Correct
variable {P : Nat → Prop}

/-- `while ¬ P x do x := x-1` from at most `k` above the maximum. -/
def above {t x0 k : Nat} (max : IsMax P t) (ge : t ≤ x0) (near : x0 ≤ t+k) :
    Loop P (fun x x' => x' = x-1) (IsMax P) x0 k where
  inv x := t ≤ x ∧ x ≤ x0
  rank x := x-t
  init := ⟨ge,Nat.le_refl _⟩
  bound := by omega
  keep x x' i out step := by
    have : t ≠ x := fun e => out (e ▸ max.1)
    omega
  drop x x' i out step := by
    have : t ≠ x := fun e => out (e ▸ max.1)
    omega
  exit x i p := by
    have := max.2 x p
    have : x = t := by omega
    exact this ▸ max

/-- `while P (x+1) do x := x+1` from at most `k` below the maximum. -/
def below (down : Down P) {t x0 k : Nat} (max : IsMax P t) (le : x0 ≤ t) (near : t ≤ x0+k) :
    Loop (fun x => ¬ P (x+1)) (fun x x' => x' = x+1) (IsMax P) x0 k where
  inv x := x0 ≤ x ∧ x ≤ t
  rank x := t-x
  init := ⟨Nat.le_refl _,le⟩
  bound := by omega
  keep x x' i more step := by
    have := max.2 _ (Classical.not_not.mp more)
    omega
  drop x x' i more step := by
    have := max.2 _ (Classical.not_not.mp more)
    omega
  exit x i done := by
    have : ¬ x+1 ≤ t := fun h => done (down _ _ h max.1)
    have : x = t := by omega
    exact this ▸ max

end Correct
end Hence.Core.Math
