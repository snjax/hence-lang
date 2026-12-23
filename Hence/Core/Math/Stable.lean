import Hence.Core.Math.Mean
import Hence.Core.Math.Solve

/-!
The amplified invariant for any number of coins, as an instance of the convex class.
`a` multiplies the sum of reserves, `S` is the sum and `Q` is `n^n` times the product.
-/
namespace Hence.Core.Math.Stable
open Poly

/-- `a*S + d ≥ a*d + d^(n+1)/Q` without fractions. -/
def Curve (a n S Q d : Nat) : Prop := d^(n+1) + a*Q*d ≤ (a*S+d)*Q

/-- The curve admits no less when reserves grow. -/
theorem Curve.grow {a n S S' Q Q' d : Nat} (hd : 0 < d) (hS : S ≤ S') (hQ : Q ≤ Q')
    (h : Curve a n S Q d) : Curve a n S' Q' d := by
  unfold Curve at *
  have pos : 0 < d^(n+1) := Nat.pow_pos hd
  generalize d^(n+1) = E at *
  have hq : 0 < Q := Nat.pos_of_ne_zero fun z => by subst z; simp at h; omega
  have slope : a*d ≤ a*S+d := by
    apply Nat.le_of_mul_le_mul_right (c := Q) _ hq
    grind
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le slope
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hQ
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hS
  have e : 0 ≤ u*r + a*v*(Q+u) := Nat.zero_le _
  rw [hr] at h
  rw [show a*(S+v)+d = a*d+r+a*v by grind]
  grind

/-- `max ? { d : Curve … d }`. -/
def level (a n S Q : Nat) : Convex := ⟨0 :: (a-1)*Q :: monomial (n-1),0,a*S*Q⟩

theorem level_iff {a n S Q d : Nat} (ha : 0 < a) (hn : 0 < n) :
    (level a n S Q).Below d ↔ Curve a n S Q d := by
  obtain ⟨b,rfl⟩ : ∃ b, a = b+1 := ⟨a-1,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, n = j+1 := ⟨n-1,by omega⟩
  unfold Convex.Below Curve level
  simp only [eval,Nat.add_sub_cancel,eval_monomial,Nat.pow_succ]
  constructor <;> intro h <;> grind

/-- The sum of the reserves is a valid start. `amgm` is `mean` for actual reserves. -/
theorem level_top {a n S Q : Nat} (ha : 0 < a) (hn : 0 < n) (amgm : Q ≤ S^n) :
    ∀ d, (level a n S Q).Below d → d ≤ S := by
  intro d h
  have h := (level_iff ha hn).mp h
  apply Classical.byContradiction
  intro lt
  have lt : S < d := by omega
  unfold Curve at h
  have p := Nat.pow_le_pow_left (Nat.le_of_lt lt) n
  have big : Q*d ≤ d^(n+1) := by
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_right d (Nat.le_trans amgm p)
  rcases Nat.eq_zero_or_pos Q with z | pos
  · subst z
    have := Nat.pow_pos (n := n+1) (show 0 < d by omega)
    omega
  · have : a*S*Q < a*d*Q := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left lt ha) pos
    grind

/-- For a level rounded up, `min ? { Above }`, the sum of the reserves is feasible, hence a start. -/
def Above (a n S Q d : Nat) : Prop := (a*S+d)*Q ≤ d^(n+1) + a*d*Q

theorem above_sum {a n S Q : Nat} (amgm : Q ≤ S^n) : Above a n S Q S := by
  have := Nat.mul_le_mul_right S amgm
  rw [← Nat.pow_succ] at this
  unfold Above
  grind

/-- Every value in the exit test is at most `(a+1)*S^(n+1)`, so this bound decides the word size. -/
theorem level_size {a n S Q d : Nat} (amgm : Q ≤ S^n) (le : d ≤ S) :
    d^(n+1) + a*Q*d ≤ (a+1)*S^(n+1) ∧ (a*S+d)*Q ≤ (a+1)*S^(n+1) := by
  have p := Nat.pow_le_pow_left le (n+1)
  have q := Nat.mul_le_mul amgm le
  have r := Nat.mul_le_mul_right S amgm
  rw [← Nat.pow_succ] at q r
  have q' := Nat.mul_le_mul_left a q
  have r' := Nat.mul_le_mul_left a r
  have e := Nat.mul_le_mul_left Q le
  constructor <;> grind

/-- With another reserve missing no final reserve restores a positive level. -/
theorem reserve_none {a n S d : Nat} (hd : 0 < d) (y : Nat) : ¬ Curve a n (S+y) (0*y) d := by
  have := Nat.pow_pos (n := n+1) hd
  simp [Curve]; omega

/-- `min ? { y : Curve … }` with `y` a further reserve besides those in `S` and `Q`. -/
def reserve (a n S Q d : Nat) : Convex := ⟨[0,(a*S+d)*Q,a*Q],a*d*Q,d^(n+1)-1⟩

theorem reserve_iff {a n S Q d y : Nat} (hd : 0 < d) :
    ¬ (reserve a n S Q d).Below y ↔ Curve a n (S+y) (Q*y) d := by
  have pos : 0 < d^(n+1) := Nat.pow_pos hd
  rw [Convex.not_below]
  unfold Curve reserve
  simp only [eval]
  generalize d^(n+1) = E at *
  obtain ⟨F,rfl⟩ : ∃ F, E = F+1 := ⟨E-1,by omega⟩
  rw [Nat.add_sub_cancel]
  constructor <;> intro h <;> grind

/-- The reserve before a trade is a valid start after the other reserves grew. -/
theorem reserve_top {a n S S' Q Q' d y : Nat} (hd : 0 < d) (hS : S ≤ S') (hQ : Q ≤ Q')
    (old : Curve a n (S+y) (Q*y) d) : ∀ z, (reserve a n S' Q' d).Below z → z ≤ y :=
  Newton.top_of_above (by simp [reserve,eval])
    ((reserve_iff hd).mpr (old.grow hd (by omega) (Nat.mul_le_mul_right y hQ)))

/-- A trade never asks for more than the reserve it started from. -/
theorem reserve_le {a n S S' Q Q' d y v : Nat} (hd : 0 < d) (hS : S ≤ S') (hQ : Q ≤ Q')
    (old : Curve a n (S+y) (Q*y) d) (new : IsMin (fun v => Curve a n (S'+v) (Q'*v) d) v) : v ≤ y :=
  new.2 y (old.grow hd (by omega) (Nat.mul_le_mul_right y hQ))

/-- With the level rounded up the old reserve can fall short, but a fixed multiple of it suffices.
    `e+1` is the least level, so `e` is not above. -/
theorem reserve_multiple {a n S Q e y : Nat} (hy : 0 < y) (least : ¬ Above a n (S+y) (Q*y) e) :
    Curve a n (S+2^(n+1)*y) (Q*(2^(n+1)*y)) (e+1) := by
  have low := Nat.lt_of_not_le least
  have k2 : 2 ≤ 2^(n+1) := by have := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega
  have grow : (e+1)^(n+1) ≤ 2^(n+1)*(e^(n+1)+1) := by
    rcases Nat.eq_zero_or_pos e with z | pos
    · subst z; simp; have := Nat.two_pow_pos (n+1); omega
    · have := Nat.pow_le_pow_left (show e+1 ≤ 2*e by omega) (n+1)
      rw [Nat.mul_pow] at this
      exact Nat.le_trans this (Nat.mul_le_mul_left _ (Nat.le_succ _))
  unfold Curve
  generalize (e+1)^(n+1) = F at *
  generalize e^(n+1) = E at *
  generalize 2^(n+1) = k at *
  have base := Nat.mul_le_mul_left k (Nat.succ_le_of_lt low)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le k2
  obtain ⟨u,rfl⟩ : ∃ u, y = u+1 := ⟨y-1,by omega⟩
  have extra : 0 ≤ (Q*((2+j)*(u+1)))*(a*(u+j*(u+1))+1) := Nat.zero_le _
  grind

end Hence.Core.Math.Stable
