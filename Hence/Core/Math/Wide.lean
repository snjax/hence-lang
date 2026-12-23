import Hence.EVM.Wide
import Hence.IR.Auto.FullMath

/-! Double words. Each operation of the solver loops equals its value over `Nat`. -/
namespace Hence.Core.Math.Wide
open EVM

/-- The number held in two words. -/
def value (h l : Nat) : Nat := l + modulus*h

variable {h l h' l' x y s w : Nat}

theorem value_lt (hh : h < modulus) (hl : l < modulus) : value h l < modulus*modulus := by
  unfold value; simp only [modulus,Nat.reducePow,Nat.reduceMul] at *; omega

/-- `mulhi`, `mul`. -/
theorem product (hx : x < modulus) (hy : y < modulus) :
    value (EVM.Wide.high x y) (x*y%modulus) = x*y := EVM.Wide.product hx hy

theorem le_iff (hl : l < modulus) (hl' : l' < modulus) :
    value h' l' ≤ value h l ↔ h' < h ∨ h' = h ∧ l' ≤ l := by
  unfold value; simp only [modulus,Nat.reducePow] at *; omega

/-- Difference with borrow, for `value h' l' ≤ value h l`. -/
theorem sub (hh : h < modulus) (hl : l < modulus) (hl' : l' < modulus)
    (le : value h' l' ≤ value h l) :
    value ((h+modulus-h'+modulus-flag (l < l'))%modulus) ((l+modulus-l')%modulus) =
      value h l - value h' l' := by
  unfold value flag at *
  simp only [modulus,Nat.reducePow] at *
  split <;> omega

/-- Sum with carry, for a sum below `2^512`. -/
theorem add (hl : l < modulus) (hl' : l' < modulus) (fit : value h l + value h' l' < modulus*modulus) :
    value ((h+h'+flag ((l+l')%modulus < l))%modulus) ((l+l')%modulus) = value h l + value h' l' := by
  unfold value flag at *
  simp only [modulus,Nat.reducePow,Nat.reduceMul] at *
  split <;> omega

/-- A double word times a word, for a product below `2^512`. -/
theorem scale (hl : l < modulus) (hw : w < modulus) (fit : value h l*w < modulus*modulus) :
    value ((EVM.Wide.high l w + h*w)%modulus) (l*w%modulus) = value h l*w := by
  have p := EVM.Wide.product hl hw
  have e : value h l*w = l*w%modulus + modulus*(EVM.Wide.high l w + h*w) := by
    unfold value; rw [Nat.mul_add,← Nat.add_assoc,p]; grind
  have small : EVM.Wide.high l w + h*w < modulus := by
    apply Nat.lt_of_mul_lt_mul_left (a := modulus)
    omega
  rw [e,Nat.mod_eq_of_lt small]; rfl

/-- `or (shl (256-s) h) (shr s l)` for a shifted value of one word. -/
theorem shift (hs' : s < 256) (hl : l < modulus) (fit : value h l / 2^s < modulus) :
    ((h*2^(256-s))%modulus ||| l/2^s) = value h l / 2^s := by
  have split : modulus = 2^(256-s)*2^s := by
    rw [← Nat.pow_add,Nat.sub_add_cancel (Nat.le_of_lt hs')]
  have low : l/2^s < 2^(256-s) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s),← split]; exact hl
  have e : value h l / 2^s = h*2^(256-s) + l/2^s := by
    unfold value
    rw [split,show l + 2^(256-s)*2^s*h = l + h*2^(256-s)*2^s by grind,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos s),Nat.add_comm]
  rw [e] at fit ⊢
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fit),← Nat.shiftLeft_eq,Nat.shiftLeft_add_eq_or_of_lt low]

/-- Shifts by a word or more leave a shifted high word. -/
theorem shift_high (hl : l < modulus) : value h l / 2^(256+s) = h/2^s := by
  unfold value
  rw [Nat.pow_add,← Nat.div_div_eq_div_mul]
  change (l+modulus*h)/modulus/2^s = _
  rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hl,Nat.zero_add]

/-- `divwide` for a dividend that is a product of two words. -/
theorem divide {d : Nat} (hx : x < modulus) (hy : y < modulus) (hd : d < modulus) (pos : 0 < d)
    (fit : x*y/d < modulus) :
    IR.Auto.FullMath.quot (EVM.Wide.high x y) (x*y%modulus) (x*y%d) d = x*y/d := by
  rw [IR.Auto.FullMath.quotCorrect hx hy hd pos,Nat.mod_eq_of_lt fit]

end Hence.Core.Math.Wide
