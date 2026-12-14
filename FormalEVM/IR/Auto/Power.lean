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

end FormalEVM.IR.Auto
