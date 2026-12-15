import FormalEVM.IR.Auto.Steps

namespace FormalEVM.IR.Auto
open EVM

variable {c : Bytes} {i : Input} {e : Storage.Env} {s t : Storage.State}
  {cap pc k x : Nat} {xs : List Nat}

/-- Read a high lane as division, even when the compiler emits SHR. -/
theorem tickRight (p : Reached c i e s cap ⟨pc,k::x::xs,[]⟩ t)
    (op : (c[pc]?.getD 0).toNat = 0x1c) (room : xs.length ≤ 1023) :
    Reached c i e s (cap+(3+0)) ⟨pc+1,(x / 2^k)::xs,[]⟩ t := by
  apply tick p
  · unfold step
    dsimp only
    rw [op]
    simp [Nat.shiftRight_eq_div_pow]
  · simp; omega

/-- Reconstruct the exact word operation. The arithmetic proof must still
    justify dropping the modulus before using the product over Nat. -/
theorem tickLeft (p : Reached c i e s cap ⟨pc,k::x::xs,[]⟩ t)
    (op : (c[pc]?.getD 0).toNat = 0x1b) (bits : k < 256) (room : xs.length ≤ 1023) :
    Reached c i e s (cap+(3+0)) ⟨pc+1,((2^k*x)%modulus)::xs,[]⟩ t := by
  apply tick p
  · unfold step
    dsimp only
    rw [op]
    simp [bits, Nat.shiftLeft_eq, Nat.mul_comm]
  · simp; omega

theorem tickMask (k : Nat) (p : Reached c i e s cap ⟨pc,(2^k-1)::x::xs,[]⟩ t)
    (op : (c[pc]?.getD 0).toNat = 0x16) (room : xs.length ≤ 1023) :
    Reached c i e s (cap+(3+0)) ⟨pc+1,(x%2^k)::xs,[]⟩ t := by
  apply tick p
  · unfold step
    dsimp only
    rw [op]
    simp [Nat.and_comm (2^k-1) x, Nat.and_two_pow_sub_one_eq_mod]
  · simp; omega

theorem tickMaskRight (k : Nat) (p : Reached c i e s cap ⟨pc,x::(2^k-1)::xs,[]⟩ t)
    (op : (c[pc]?.getD 0).toNat = 0x16) (room : xs.length ≤ 1023) :
    Reached c i e s (cap+(3+0)) ⟨pc+1,(x%2^k)::xs,[]⟩ t := by
  apply tick p
  · unfold step
    dsimp only
    rw [op]
    simp [Nat.and_two_pow_sub_one_eq_mod]
  · simp; omega

/-- A shifted union checks the unbounded argument as well as the wrapped sum.
    Only the old value must be bounded in advance. At 256 bits the OR check
    could never reject, even if the mathematical sum overflows. -/
theorem capacityBranch {n dst : Nat}
    (p : Reached c i e s cap ⟨pc,dst::((n ||| ((n+x)%modulus)) / 2^k)::
      ((n+x)%modulus)::n::xs,[]⟩ t)
    (bound : x < 2^k) (bits : k < 256)
    (op : (c[pc]?.getD 0).toNat = 0x57) (ok : dst ∈ jumpdests c) (room : xs.length ≤ 1020) :
    (x+n < 2^k ∧ Reached c i e s (cap+10) ⟨pc+1,(x+n)::n::xs,[]⟩ t) ∨
    (¬ x+n < 2^k ∧ Reached c i e s (cap+10) ⟨dst,((n+x)%modulus)::n::xs,[]⟩ t) := by
  have wide : 2^k + 2^k ≤ modulus := by
    rw [← Nat.mul_two, ← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) bits
  have iff : (n ||| ((n+x)%modulus)) / 2^k = 0 ↔ x+n < 2^k := by
    rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_or_distrib, Nat.or_eq_zero_iff,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _),
      Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]
    constructor
    · rintro ⟨hn,hs⟩
      rw [Nat.mod_eq_of_lt (by omega)] at hs
      omega
    · intro hs
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  rcases branch p op ok (by simp; omega) with ⟨yes,h⟩ | ⟨no,h⟩
  · have small := iff.mp yes
    rw [Nat.mod_eq_of_lt (show n+x < modulus by omega), Nat.add_comm n x] at h
    exact .inl ⟨small,h⟩
  · exact .inr ⟨fun hx => no (iff.mpr hx),h⟩

end FormalEVM.IR.Auto
