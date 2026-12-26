/-!
The level of a StableSwap pool, without real numbers. `S` is the sum of the balances and `Q` is `n^n` times their product.
With the amplification `A`, `c = n*A` for the pools of Curve, the level is the root `D` of
`D^(n+1) + c*D*Q = (c*S + D) * Q`. A contract rounds it, so a trade shows only that a whole number `D` lies between the levels
before and after. That is enough: such facts can be chained, and a pool cannot lose one coin without getting another.

An import writes these inequalities out as a definition with the name that the curve has in the source, so
`Above` and `Below` match them.
-/
namespace Hence.Core.Spec.Level

/-- `level >= D` and `level <= D`, as the import writes them. -/
def Above (m c S Q D : Nat) : Prop := D^m + c*D*Q ≤ (c*S + D) * Q
def Below (m c S Q D : Nat) : Prop := (c*S + D) * Q ≤ D^m + c*D*Q

variable {m c S Q S' Q' S'' Q'' D E : Nat}

theorem pow_lt (hm : m ≠ 0) (h : D < E) : D^m < E^m := Nat.pow_lt_pow_left h hm

/-- With the same balances a larger number is further above the level. -/
theorem Below.above_le (hm : m ≠ 0) (hc : 0 < c) (b : Below m c S Q D) (a : Above m c S Q E) : E ≤ D := by
  refine Nat.le_of_not_lt fun h => ?_
  have p := pow_lt hm h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hc
  unfold Below at b; unfold Above at a
  grind

theorem Above.less (hc : 0 < c) (a : Above m c S Q E) (h : D ≤ E) : Above m c S Q D := by
  have p : D^m ≤ E^m := Nat.pow_le_pow_left h m
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hc
  unfold Above at *
  grind

/-- Both with the slack `T = c*S + D - c*D`, which can be negative. -/
theorem above_iff : Above m c S Q D ↔ ((D^m : Nat) : Int) ≤ Q * (c*S + D - c*D : Int) := by
  unfold Above
  rw [← Int.ofNat_le]; push_cast; constructor <;> intro h <;> grind
theorem below_iff : Below m c S Q D ↔ (Q * (c*S + D - c*D : Int)) ≤ ((D^m : Nat) : Int) := by
  unfold Below
  rw [← Int.ofNat_le]; push_cast; constructor <;> intro h <;> grind

theorem Above.slack (pos : 0 < D) (a : Above m c S Q D) : (0:Int) < Q ∧ (0:Int) < c*S + D - c*D := by
  have p : (0:Int) < ((D^m : Nat) : Int) := Int.ofNat_lt.mpr (Nat.pow_pos pos)
  have a := Int.lt_of_lt_of_le p (above_iff.mp a)
  have q : (0:Int) < Q := by
    rcases Nat.eq_zero_or_pos Q with z | z
    · subst z; simp at a
    · exact Int.ofNat_lt.mpr z
  exact ⟨q, Int.pos_of_mul_pos_right a q⟩

/-- More of any coin does not lower the level. -/
theorem Above.more (pos : 0 < D) (a : Above m c S Q D) (hS : S ≤ S') (hQ : Q ≤ Q') : Above m c S' Q' D := by
  have ⟨q, t⟩ := a.slack pos
  have hs : (c*S : Int) ≤ c*S' := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hS) (Int.natCast_nonneg _)
  exact above_iff.mpr (Int.le_trans (above_iff.mp a)
    (Int.mul_le_mul (Int.ofNat_le.mpr hQ) (by omega) (by omega) (Int.natCast_nonneg _)))

theorem Below.fewer (b : Below m c S Q D) (hS : S' ≤ S) (hQ : Q' ≤ Q) : Below m c S' Q' D := by
  have h := below_iff.mp b
  apply below_iff.mpr
  have s : (c*S' : Int) ≤ c*S := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hS) (Int.natCast_nonneg c)
  by_cases t : (0:Int) ≤ c*S' + D - c*D
  · have one := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hQ) t
    have two : (Q * (c*S' + D - c*D) : Int) ≤ Q * (c*S + D - c*D) := Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg Q)
    omega
  · have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg Q') (show (c*S' + D - c*D : Int) ≤ 0 by omega)
    omega

/-- The level has not fallen: nothing has become less, or some whole number lies between the levels before and after. -/
def Kept (m c : Nat) (S Q S' Q' : Nat) : Prop := (S ≤ S' ∧ Q ≤ Q') ∨ ∃ D, 0 < D ∧ Below m c S Q D ∧ Above m c S' Q' D

theorem Kept.trans (hm : m ≠ 0) (hc : 0 < c) (h : Kept m c S Q S' Q') (g : Kept m c S' Q' S'' Q'') : Kept m c S Q S'' Q'' := by
  rcases h with ⟨s, q⟩ | ⟨D, pos, b, a⟩ <;> rcases g with ⟨s', q'⟩ | ⟨E, pos', b', a'⟩
  · exact .inl ⟨Nat.le_trans s s', Nat.le_trans q q'⟩
  · exact .inr ⟨E, pos', b'.fewer s q, a'⟩
  · exact .inr ⟨D, pos, b, a.more pos s' q'⟩
  · exact .inr ⟨D, pos, b, a'.less hc (b'.above_le hm hc a)⟩

/-- No free coins: if neither the sum nor the product has grown, the sum is the same. -/
theorem Kept.no_free (hc : 0 < c) (h : Kept m c S Q S' Q') (hS : S' ≤ S) (hQ : Q' ≤ Q) : S' = S := by
  rcases h with ⟨s, _⟩ | ⟨D, pos, b, a⟩
  · omega
  refine Nat.le_antisymm hS (Nat.le_of_not_lt fun less => ?_)
  have ⟨q, t⟩ := a.slack pos
  have hs : (c*S' : Int) < c*S := Int.mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr less) (Int.ofNat_lt.mpr hc)
  have one : (Q' * (c*S' + D - c*D) : Int) < Q' * (c*S + D - c*D) := Int.mul_lt_mul_of_pos_left (by omega) q
  have two : (Q' * (c*S + D - c*D) : Int) ≤ Q * (c*S + D - c*D) :=
    Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hQ) (by omega)
  have := above_iff.mp a; have := below_iff.mp b
  omega

end Hence.Core.Spec.Level
