import Hence.DSL.Examples.StableMath

namespace Hence.DSL.Examples.StableMath

def fee (gross : Nat) := gross / stableFeeDivisor
def payout (gross scale : Nat) := (gross - fee gross) / scale
def admin (gross scale : Nat) := fee gross / stableAdminDivisor / scale
def debited (gross scale : Nat) := (payout gross scale + admin gross scale) * scale

variable {x y z d k u v g scale reserve : Nat}

def Floor (n denominator answer : Nat) : Prop :=
  answer * denominator ≤ n ∧ n < (answer+1) * denominator

theorem divides {n m : Nat} (positive : 0 < m) : Floor n m (n / m) :=
  ⟨Nat.div_mul_le_self _ _,(Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_self _)⟩

theorem Floor.unique {n m q : Nat} (bounds : Floor n m q) (positive : 0 < m) : q = n / m := by
  have lo := (Nat.le_div_iff_mul_le positive).mpr bounds.1
  have hi := (Nat.div_lt_iff_lt_mul positive).mpr bounds.2
  omega

theorem rounded (g : Nat) (unit : 0 < scale) :
    Floor g stableFeeDivisor (fee g) ∧ Floor (g - fee g) scale (payout g scale) ∧
    Floor (fee g) stableAdminDivisor (fee g / stableAdminDivisor) ∧ Floor (fee g / stableAdminDivisor) scale (admin g scale) :=
  ⟨divides (by decide),divides unit,divides (by decide),divides unit⟩

theorem fee_bound (g : Nat) : fee g ≤ g := Nat.div_le_self ..

theorem debit_bound (g scale : Nat) : debited g scale ≤ g := by
  have paid : payout g scale * scale ≤ g - fee g := Nat.div_mul_le_self _ _
  have treasury : admin g scale * scale ≤ fee g / stableAdminDivisor := Nat.div_mul_le_self _ _
  have low := fee_bound g
  unfold debited
  rw [Nat.add_mul]
  omega

/-- The certificate is a lower bound on the invariant after retaining LP
    fees and all remainders of conversions to native token units. -/
theorem retained (priced : Boundary.Crosses (upperY u z d) v) (le : v ≤ y) (scale : Nat) :
    Above u (y - debited (y-v) scale) z d := by
  have hi := priced.1
  simp [upperY] at hi
  exact Above.raiseY hi (by have h := debit_bound (y-v) scale; omega)

/-- The same D separates every invariant level achievable before the trade
    from the levels achieved after it. This includes the issued LP shares. -/
theorem no_dilution (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (pre : Above x y z k) (cap : Boundary.Crosses (upperD x y z) d)
    (priced : Boundary.Crosses (upperY u z d) v) (le : v ≤ y) (scale : Nat) :
    Above u (y - debited (y-v) scale) z k := by
  apply (retained priced le scale).lower
  have hi := cap.1
  simp [upperD] at hi
  by_cases lt : d < k
  · exact False.elim (Nat.not_lt_of_ge (Nat.le_trans pre hi)
      (rhs_strict (weight_pos hx hy hz) lt))
  · omega

theorem virtual_minimum (priced : Boundary.Crosses (upperY u z d) v)
    (possible : Above u reserve z d) : v ≤ reserve := by
  apply priced.le (y_mono _ _ _)
  simp [upperY]
  exact possible

theorem normalized_coverage
    {cash fees : Nat} (cover : y + fees*scale ≤ cash*scale)
    (bound : debited g scale ≤ y) :
    y - debited g scale + (fees + admin g scale)*scale ≤ (cash - payout g scale)*scale := by
  rw [Nat.add_mul,Nat.sub_mul]
  unfold debited at bound ⊢
  rw [Nat.add_mul] at bound ⊢
  omega

theorem balanced (q : Nat) : lhs q q q = rhs (weight q q q) (3*q) := by
  unfold lhs rhs weight fourth
  rw [show q+q+q = 3*q by omega]
  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  -- Normalize constants after pulling the common fourth power to the right.
  grind +ring

end Hence.DSL.Examples.StableMath
