import FormalEVM.DSL.Examples.Liquidity
import FormalEVM.DSL.Examples.V1Math

namespace FormalEVM.DSL.Examples.Liquidity
open scoped FormalEVM.DSL.Examples.V1

/-- Exact LP shares determine the charge, rounded up, and redemption, rounded down.
    The variables denote one reserve, the number of LP units and total supply. -/
def charge (x m s : Nat) : Nat := (x * m + s - 1) / s
def payout (x m s : Nat) : Nat := x * m / s

variable {x y m s a b dx dy : Nat}

/-- Smallest integral payment covering the depositor's fraction. -/
theorem charge_le (pos : 0 < s) : charge x m s ≤ a ↔ x * m ≤ a * s := by
  unfold charge
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul pos, Nat.succ_mul]
  omega

/-- Largest integral payout covered by the surrendered fraction. -/
theorem le_payout (pos : 0 < s) : a ≤ payout x m s ↔ a * s ≤ x * m :=
  Nat.le_div_iff_mul_le pos

theorem rounding (x m : Nat) (pos : 0 < s) :
    x * m ≤ charge x m s * s ∧ charge x m s * s < x * m + s ∧
    payout x m s * s ≤ x * m ∧ x * m < payout x m s * s + s := by
  have hi : (x * m + s - 1) / s * s ≤ x * m + s - 1 := Nat.div_mul_le_self _ _
  have lo := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (x * m / s))
  rw [Nat.succ_mul] at lo
  exact ⟨(charge_le pos).mp (Nat.le_refl _),by unfold charge; omega,
    Nat.div_mul_le_self _ _,lo⟩

theorem payout_le (fit : m ≤ s) (x : Nat) : payout x m s ≤ x :=
  by
    by_cases hs : s = 0
    · simp [payout,hs]
    exact Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left x fit))
      (Nat.le_of_eq (Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hs)))

theorem payout_lt (fit : m < s) (pos : 0 < x) : payout x m s < x :=
  (Nat.div_lt_iff_lt_mul (by omega : 0 < s)).mpr (Nat.mul_lt_mul_of_pos_left fit pos)

theorem payout_all (pos : 0 < s) (x : Nat) : payout x s s = x :=
  Nat.mul_div_cancel _ pos

theorem join_rate (x m : Nat) (pos : 0 < s) :
    x * (s + m) ≤ (x + charge x m s) * s := by
  rw [Nat.mul_add,Nat.add_mul]
  exact Nat.add_le_add_left (rounding x m pos).1 _

theorem exit_rate (x m s : Nat) :
    x * (s - m) ≤ (x - payout x m s) * s := by
  rw [Nat.mul_sub,Nat.sub_mul]
  exact Nat.sub_le_sub_left (Nat.div_mul_le_self _ _) _

/-- Any holder's redeemable amount for a fixed number of units is monotone
    under a nondecreasing rate, including the holder's own rounding to Nat. -/
theorem holder_claim {t : Nat} (pre : 0 < s) (post : 0 < t)
    (rate : x * t ≤ y * s) (units : Nat) : payout x units s ≤ payout y units t := by
  rw [le_payout post]
  apply Nat.le_of_mul_le_mul_right _ pre
  calc
    _ = payout x units s * s * t := by ac_rfl
    _ ≤ x * units * t :=
      Nat.mul_le_mul_right _ ((rounding x units pre).2.2.1)
    _ = x * t * units := by ac_rfl
    _ ≤ y * s * units := Nat.mul_le_mul_right _ rate
    _ = _ := by ac_rfl

theorem fee_retained (fair : V1.Fair x y dx dy) (fits : dy ≤ y) :
    1000 * (x * y) + (1000 - v1NetPermille) * (dx * (y - dy)) ≤ 1000 * ((x + dx) * (y - dy)) := by
  have h : x * (y - dy) + x * dy = x * y := by
    rw [← Nat.mul_add, Nat.sub_add_cancel fits]
  rw [Nat.add_mul]
  unfold V1.Fair at fair
  omega

def X (q : State) := q (.scalar "reserveA")
def Y (q : State) := q (.scalar "reserveB")
def S (q : State) := q (.scalar "shares")
def U (q : State) (i : Nat) := q (.field "units" i)

/-- The relative value of one unit is measured as the geometric mean of
    reserves per share. Cross products avoid square roots and division. -/
def NoDilution (p q : State) : Prop := X p * Y p * (S q)^2 ≤ X q * Y q * (S p)^2

/-- Stronger statement for liquidity operations. Swaps move the price,
    so only the joint bound applies to them. -/
def Rates (p q : State) : Prop := X p * S q ≤ X q * S p ∧ Y p * S q ≤ Y q * S p

variable {p q r : State}

theorem Rates.noDilution (h : Rates p q) : NoDilution p q := by
  unfold NoDilution
  simp only [Nat.pow_two]
  calc
    _ = X p * S q * (Y p * S q) := by ac_rfl
    _ ≤ X q * S p * (Y q * S p) := Nat.mul_le_mul h.1 h.2
    _ = _ := by ac_rfl

theorem Rates.claims (h : Rates p q) (pre : 0 < S p) (post : 0 < S q) (units : Nat) :
    payout (X p) units (S p) ≤ payout (X q) units (S q) ∧
    payout (Y p) units (S p) ≤ payout (Y q) units (S q) :=
  ⟨holder_claim pre post h.1 units,holder_claim pre post h.2 units⟩

theorem NoDilution.refl (p : State) : NoDilution p p := Nat.le_refl _

theorem NoDilution.trans (l : NoDilution p q) (h : NoDilution q r) (active : 0 < S q) :
    NoDilution p r := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos active (n := 2))
  calc
    _ = X p * Y p * S q ^ 2 * S r ^ 2 := by ac_rfl
    _ ≤ X q * Y q * S p ^ 2 * S r ^ 2 := Nat.mul_le_mul_right _ l
    _ = X q * Y q * S r ^ 2 * S p ^ 2 := by ac_rfl
    _ ≤ X r * Y r * S q ^ 2 * S p ^ 2 := Nat.mul_le_mul_right _ h
    _ = _ := by ac_rfl

/-- Once the initial total is bounded by the fixed asset supply, the
    deposit ceiling is redundant for any economically realizable state.
    This also covers a hypothetical proposed next state before the cap. -/
theorem shares_bound (h : NoDilution p q)
    (seed : X p = S p) (active : 0 < S p) (positive : 0 < Y p)
    (supply : S p ≤ 10^24) (left : X q ≤ 10^24) (right : Y q ≤ 10^24) :
    S q ≤ 10^36 := by
  unfold NoDilution at h
  rw [seed,Nat.pow_two (S p)] at h
  have bound : S q ^ 2 ≤ 10^24 * 10^24 * 10^24 := by
    apply Nat.le_of_mul_le_mul_right _ active
    calc
      _ = S p * 1 * S q ^ 2 := by rw [Nat.mul_one,Nat.mul_comm]
      _ ≤ S p * Y p * S q ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ positive)
      _ ≤ _ := h
      _ = X q * Y q * S p * S p := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul left right) supply)
  by_cases small : S q ≤ 10^36
  · exact small
  have larger : (10^36)^2 < (S q)^2 := by
    simp only [Nat.pow_two]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (m := S q) (by omega) (by decide))
      (Nat.mul_le_mul_left _ (by omega))
  omega

end FormalEVM.DSL.Examples.Liquidity
