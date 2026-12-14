import HashStep

open private FormalEVM.EVM.Keccak.laneMask
  FormalEVM.EVM.Keccak.lane
  FormalEVM.EVM.Keccak.rotate
  FormalEVM.EVM.Keccak.pack
  from FormalEVM.EVM.Keccak
open private Ethereum.Crypto.Keccak256.rotl
  from Ethereum.Crypto.Keccak256

namespace FormalEVM.Bridge.Keccak
open Ethereum.Crypto.Keccak256 (Lanes)
open FormalEVM.EVM

/-- Projection of the packed Keccak state to one 64-bit lane. -/
def cut (s j : Nat) := (s >>> (64*j)) % 2^64

theorem limit (s j : Nat) : cut s j < 2^64 := Nat.mod_lt _ (by decide)

theorem lane (s x y : Nat) : FormalEVM.EVM.Keccak.lane s x y = cut s (5*y+x) :=
  Nat.and_two_pow_sub_one_eq_mod _ 64

theorem rotate (s r : Nat) : FormalEVM.EVM.Keccak.rotate s r = Ethereum.Crypto.Keccak256.rotl s r := by
  unfold FormalEVM.EVM.Keccak.rotate
  rw [show FormalEVM.EVM.Keccak.laneMask = 2^64 - 1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
  rfl

theorem bound {s : Nat} (h : s < 2^64) (r : Nat) : Ethereum.Crypto.Keccak256.rotl s r < 2^64 :=
  Nat.or_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) h)

theorem xor (x y j : Nat) : cut (x ^^^ y) j = cut x j ^^^ cut y j := by
  unfold cut; rw [Nat.shiftRight_xor_distrib,Nat.xor_mod_two_pow]

theorem join (x y j : Nat) : cut (x ||| y) j = cut x j ||| cut y j := by
  unfold cut; rw [Nat.shiftRight_or_distrib,Nat.or_mod_two_pow]

theorem down (s i j : Nat) : cut (s >>> (64*i)) j = cut s (i+j) := by
  unfold cut; rw [←Nat.shiftRight_add,Nat.mul_add]

theorem up (s i j : Nat) : cut (s <<< (64*i)) j = if i ≤ j then cut s (j-i) else 0 := by
  unfold cut
  split
  next h =>
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
      Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
      decide_eq_true (by omega : 64*j+k ≥ 64*i),Bool.true_and,
      show 64*j+k-64*i=64*(j-i)+k by omega]
  next h =>
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_shiftLeft]
    by_cases lt : k < 64
    · simp only [decide_eq_false (by omega : ¬64*j+k ≥ 64*i),Bool.false_and,Bool.and_false]
      simp
    · simp [lt]

theorem small {s : Nat} (h : s < 2^64) (j : Nat) :
    cut s j = if j = 0 then s else 0 := by
  unfold cut
  split
  · subst j; exact Nat.mod_eq_of_lt h
  next nz =>
    have large : s < 2^(64*j) :=
      Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt large,Nat.zero_mod]

theorem single {s : Nat} (h : s < 2^64) (i j : Nat) :
    cut (s <<< (64*i)) j = if j = i then s else 0 := by
  rw [up,small h]; split_ifs <;> (first | rfl | omega)

theorem pack (f : Nat → Nat) (h : ∀ i, f i < 2^64) (n j : Nat) :
    cut (FormalEVM.EVM.Keccak.pack n f) j = if j < n then f j else 0 := by
  unfold FormalEVM.EVM.Keccak.pack
  induction n with
  | zero => simp [cut]
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
      join,ih,single (h n)]
    by_cases eq : j = n
    · subst j; simp
    · rw [ite_eq_right eq,Nat.or_zero]
      split_ifs <;> first | rfl | omega

end FormalEVM.Bridge.Keccak
