import Hence.Core.Math.Basic

/-! Counting rounds of a recurrence from a monotone majorant. -/
namespace Hence.Core.Math

/-- `n` applications of `g`. -/
def after (g : Nat → Nat) : Nat → Nat → Nat
  | 0, e => e
  | n+1, e => after g n (g e)

/-- Rounds until zero. The cap `e-1` makes the count total. -/
def steps (g : Nat → Nat) (e : Nat) : Nat :=
  if h : e = 0 then 0 else steps g (min (g e) (e-1)) + 1
termination_by e
decreasing_by omega

variable {g : Nat → Nat}

theorem steps_zero : steps g 0 = 0 := by rw [steps]; simp

theorem steps_pos {e : Nat} (h : e ≠ 0) (cap : g e ≤ e-1) : steps g e = steps g (g e) + 1 := by
  rw [steps]; simp [h,Nat.min_eq_left cap]

theorem steps_mono (mono : ∀ a b, a ≤ b → g a ≤ g b) (cap : ∀ e, g e ≤ e-1) {a b : Nat}
    (h : a ≤ b) : steps g a ≤ steps g b := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    by_cases za : a = 0
    · subst za; rw [steps_zero]; exact Nat.zero_le _
    · have zb : b ≠ 0 := by omega
      rw [steps_pos za (cap a),steps_pos zb (cap b)]
      have := cap b
      exact Nat.succ_le_succ (ih (g b) (by omega) (mono a b h))

theorem steps_le (cap : ∀ e, g e ≤ e-1) {n e : Nat} (h : after g n e = 0) : steps g e ≤ n := by
  induction n generalizing e with
  | zero => have : e = 0 := h; subst this; rw [steps_zero]; exact Nat.le_refl _
  | succ n ih =>
    by_cases z : e = 0
    · subst z; rw [steps_zero]; exact Nat.zero_le _
    · rw [steps_pos z (cap e)]
      exact Nat.succ_le_succ (ih h)

/-- Majorant for one Newton round on the distance `e` to the first infeasible point.
    `k` is the degree, `W` the precision of the quotient, `L` a lower bound for that
    point. The terms are the unit decrement, quadratic convergence and the linear rate. -/
def shrink (k K W L e : Nat) : Nat :=
  min (e-1) (min (1 + e*(K*e*W + 2*(L+e)) / (2*(L+e)*W)) (e+1 - e*W/(k*(W+1))))

theorem shrink_cap (k K W L e : Nat) : shrink k K W L e ≤ e-1 := Nat.min_le_left _ _

private theorem linear_mono {W D : Nat} (h : W ≤ D) {a b : Nat} (le : a ≤ b) :
    a+1 - a*W/D ≤ b+1 - b*W/D := by
  rcases Nat.eq_zero_or_pos D with z | pos
  · subst z; simp; omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le le
  have : (a+r)*W/D ≤ a*W/D + r := by
    rw [← Nat.add_mul_div_right _ _ pos]
    apply Nat.div_le_div_right
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left r h) _
  omega

private theorem quadratic_mono {K W L : Nat} (hW : 0 < W) (hL : 0 < L) {a b : Nat} (le : a ≤ b) :
    a*(K*a*W + 2*(L+a)) / (2*(L+a)*W) ≤ b*(K*b*W + 2*(L+b)) / (2*(L+b)*W) := by
  rw [Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hW)]
  have q := Nat.div_mul_le_self (a*(K*a*W + 2*(L+a))) (2*(L+a)*W)
  generalize a*(K*a*W + 2*(L+a)) / (2*(L+a)*W) = v at *
  suffices (L+a)*(v*(2*(L+b)*W)) ≤ (L+a)*(b*(K*b*W + 2*(L+b))) from
    Nat.le_of_mul_le_mul_left this (by omega)
  have q := Nat.mul_le_mul_left (L+b) q
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le le
  have h1 : 0 ≤ K*W*(L*(2*a*r+r*r) + a*r*(a+r)) := Nat.zero_le _
  have h2 : 0 ≤ r*(L+a)*(L+a+r) := Nat.zero_le _
  grind

theorem shrink_mono {k K W L : Nat} (hk : 0 < k) (hW : 0 < W) (hL : 0 < L) (a b : Nat)
    (le : a ≤ b) : shrink k K W L a ≤ shrink k K W L b := by
  have h1 := linear_mono (W := W) (D := k*(W+1))
    (Nat.le_trans (Nat.le_succ W) (Nat.le_mul_of_pos_left _ hk)) le
  have h2 := quadratic_mono (K := K) hW hL le
  unfold shrink
  omega

/-- Decidable iteration bound, uniform over all limits below `2^bits`, for a start at most
    `R` times the first infeasible point. -/
def covers (k K W R bits N : Nat) : Bool :=
  (List.range bits).all fun i => after (shrink k K W (2^i)) N (min ((R-1)*2^(i+1)) (2^bits)) == 0

theorem covers_steps {k K W R bits N z x : Nat} (hk : 0 < k) (hW : 0 < W) (pos : 0 < z)
    (h : covers k K W R bits N = true) (small : z < 2^bits) (size : x < 2^bits)
    (ratio : x ≤ R*z) :
    steps (shrink k K W (2^z.log2)) (x-z) ≤ N := by
  have low : 2^z.log2 ≤ z := Nat.log2_self_le (by omega)
  have high : z < 2^(z.log2+1) := Nat.lt_log2_self
  have i : z.log2 < bits := (Nat.log2_lt (by omega)).mpr small
  have fit := List.all_eq_true.mp h z.log2 (List.mem_range.mpr i)
  have fit := steps_le (shrink_cap _ _ _ _) (eq_of_beq fit)
  refine Nat.le_trans (steps_mono (shrink_mono hk hW (Nat.two_pow_pos _)) (shrink_cap _ _ _ _) ?_) fit
  have : x-z ≤ (R-1)*z := by rw [Nat.sub_mul]; omega
  exact Nat.le_min.mpr ⟨Nat.le_trans this (Nat.mul_le_mul_left _ (Nat.le_of_lt high)),by omega⟩

end Hence.Core.Math
