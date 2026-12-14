import FormalEVM.EVM.Machine
import Ethereum.UInt256

/-!
Unsigned arithmetic at the boundary between EVMLean's Fin representation
and the bounded Nat operands of FormalEVM.EVM.step. All zero-divisor cases
are included. MULMOD retains the full product until the remainder.
-/
namespace FormalEVM.Bridge.Word
open Ethereum (UInt256)
open FormalEVM.EVM

variable (a b c : UInt256)

theorem fits (a : UInt256) : a.toNat < 2^256 := a.val.isLt
theorem z_nat : (⟨0⟩ : UInt256).toNat = 0 := rfl

theorem eq_nat : a = b ↔ a.toNat = b.toNat := by
  constructor
  · exact congrArg UInt256.toNat
  · intro h
    exact congrArg UInt256.mk (Fin.ext h)

theorem add : (a+b).toNat = (a.toNat + b.toNat) % modulus := rfl
theorem mul : (a*b).toNat = (a.toNat * b.toNat) % modulus := rfl
theorem div : (a/b).toNat = a.toNat / b.toNat := rfl

theorem sub : (a-b).toNat = (a.toNat + modulus - b.toNat) % modulus := by
  change (modulus - b.toNat + a.toNat) % modulus = _
  congr 1
  have := fits b
  unfold modulus
  omega

theorem rem : (UInt256.mod a b).toNat = if b.toNat = 0 then 0 else a.toNat % b.toNat := by
  have zero : b.val = 0 ↔ b.toNat = 0 := Fin.ext_iff
  simp only [UInt256.mod,beq_iff_eq,zero]
  split <;> rfl

theorem ternary : (UInt256.mulMod a b c).toNat =
    if c.toNat = 0 then 0 else a.toNat * b.toNat % c.toNat := by
  simp only [UInt256.mulMod,UInt256.eq0,beq_iff_eq,eq_nat,z_nat]
  split
  · rfl
  next ne =>
    apply UInt256.toNat_ofNat_of_lt
    exact Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero ne)) c.val.isLt

theorem band : (UInt256.land a b).toNat = a.toNat &&& b.toNat :=
  Nat.mod_eq_of_lt (Nat.and_lt_two_pow _ (fits b))

theorem bor : (UInt256.lor a b).toNat = a.toNat ||| b.toNat :=
  Nat.mod_eq_of_lt (Nat.or_lt_two_pow (fits a) (fits b))

theorem bxor : (UInt256.xor a b).toNat = a.toNat ^^^ b.toNat :=
  Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (fits a) (fits b))

theorem invert : (UInt256.lnot a).toNat = modulus - 1 - a.toNat := by
  rw [UInt256.lnot,sub,UInt256.toNat_ofNat_of_lt (by unfold UInt256.size; omega)]
  have h := fits a
  have aux : UInt256.size - 1 + modulus - a.toNat = modulus - 1 - a.toNat + modulus := by
    unfold UInt256.size modulus; omega
  rw [aux,Nat.add_mod_right,Nat.mod_eq_of_lt]
  unfold modulus; omega

theorem left : (UInt256.shiftLeft b a).toNat =
    if a.toNat < 256 then (b.toNat <<< a.toNat) % modulus else 0 := by
  have ge : a.val ≥ 256 ↔ ¬a.toNat < 256 := Nat.not_lt.symm
  simp only [UInt256.shiftLeft,ge]
  by_cases h : a.toNat < 256 <;> simp only [h,not_true_eq_false,not_false_eq_true,↓reduceIte] <;> rfl

theorem right : (UInt256.shiftRight b a).toNat = b.toNat >>> a.toNat := by
  unfold UInt256.shiftRight
  split
  next large =>
    have wide : 2^256 ≤ 2^a.toNat := Nat.pow_le_pow_right (by decide) large
    exact (Nat.shiftRight_eq_zero _ _ (Nat.lt_of_lt_of_le (fits b) wide)).symm
  · exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (fits b))

theorem byte : (UInt256.byteAt a b).toNat = byteAt a.toNat b.toNat := by
  unfold UInt256.byteAt byteAt
  split
  next large =>
    have far : ¬a.toNat < 32 := Nat.not_lt.mpr large
    rw [ite_eq_right far]
    rfl
  next small =>
    have near : a.toNat < 32 := Nat.lt_succ_of_le (Nat.le_of_not_gt small)
    rw [ite_eq_left near]
    change (UInt256.land (UInt256.shiftRight b (UInt256.ofNat ((31-a.toNat)*8))) ⟨255⟩).toNat = _
    rw [band,right,UInt256.toNat_ofNat_of_lt (by unfold UInt256.size; omega),Nat.mul_comm _ 8]
    exact Nat.and_two_pow_sub_one_eq_mod _ 8

theorem lt : (UInt256.lt a b).toNat = flag (a.toNat < b.toNat) := by
  have rel : a < b ↔ a.toNat < b.toNat := Iff.rfl
  simp only [UInt256.lt,UInt256.fromBool,Bool.toUInt256,decide_eq_true_eq,rel,flag]
  split <;> rfl

theorem gt : (UInt256.gt a b).toNat = flag (a.toNat > b.toNat) := by
  have rel : a > b ↔ a.toNat > b.toNat := Iff.rfl
  simp only [UInt256.gt,UInt256.fromBool,Bool.toUInt256,decide_eq_true_eq,rel,flag]
  split <;> rfl

theorem equal : (UInt256.eq a b).toNat = flag (a.toNat = b.toNat) := by
  simp only [UInt256.eq,UInt256.fromBool,Bool.toUInt256,decide_eq_true_eq,eq_nat,flag]
  split <;> rfl

theorem zero : (UInt256.isZero a).toNat = flag (a.toNat = 0) := by
  simp only [UInt256.isZero,UInt256.fromBool,Bool.toUInt256,UInt256.eq0,beq_iff_eq,
    eq_nat,z_nat,flag]
  split <;> rfl

end FormalEVM.Bridge.Word
