import Permute

/-!
The frame proof only needs 64-byte hashes. ABI selectors, error selectors
and log topics have other lengths. Prove the entire variable-length sponge
against EVMLean, including the 0x81 case and empty final rate blocks.
-/
open private FormalEVM.EVM.Keccak.little
  FormalEVM.EVM.Keccak.permute
  from FormalEVM.EVM.Keccak
open private Ethereum.Crypto.Keccak256.ofBytes
  Ethereum.Crypto.Keccak256.testBit_ofBytes
  Ethereum.Crypto.Keccak256.padded
  Ethereum.Crypto.Keccak256.absorbBlocks
  from Ethereum.Crypto.Keccak256

namespace FormalEVM.Bridge.Keccak
open Ethereum.Crypto.Keccak256 (Lanes)
open FormalEVM.EVM

set_option exponentiation.threshold 1200

private theorem little (data : Bytes) : FormalEVM.EVM.Keccak.little data = Ethereum.Crypto.Keccak256.ofBytes data := by
  unfold FormalEVM.EVM.Keccak.little
  induction data with
  | nil => rfl
  | cons b bs ih => rw [List.foldr_cons,ih]; rfl

private theorem littleLimit (data : Bytes) : Ethereum.Crypto.Keccak256.ofBytes data < 2^(8*data.length) := by
  induction data with
  | nil => decide
  | cons b bs ih =>
    rw [Ethereum.Crypto.Keccak256.ofBytes,List.length_cons,Nat.mul_add,Nat.mul_one]
    apply Nat.or_lt_two_pow
    · exact Nat.lt_of_lt_of_le b.toNat_lt
        (Nat.pow_le_pow_right (n:=2) (i:=8) (j:=8*bs.length+8) (by decide) (by omega))
    · rw [Nat.shiftLeft_eq,Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (by decide)

private theorem nonoverlap {s n : Nat} (h : s < 2^n) :
    s ^^^ 2^n = s ||| 2^n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow]
  by_cases eq : n=i
  · subst i; rw [Nat.testBit_lt_two_pow h]; simp
  · simp [eq]

private theorem high (s : Nat) (h : s < 2^1088) (j : Nat) (large : 17 ≤ j) :
    cut s j = 0 := by
  have bound : s < 2^(64*j) :=
    Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))
  rw [cut,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt bound,Nat.zero_mod]

def pad (bs : Bytes) (k : Nat) :=
  Ethereum.Crypto.Keccak256.ofBytes bs ||| 2^(8*bs.length) ||| 2^(1088*(k+1)-1)

private theorem tail (bs : Bytes) (k : Nat) (len : 136 ≤ bs.length) :
    pad bs (k+1) >>> 1088 = pad (bs.drop 136) k := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [pad,Nat.testBit_shiftRight,Nat.testBit_or,Nat.testBit_two_pow,
    Ethereum.Crypto.Keccak256.testBit_ofBytes,List.length_drop]
  simp only [show (1088+i)/8=136+i/8 by omega,show (1088+i)%8=i%8 by omega,
    List.getD, List.getElem?_drop]
  rw [show decide (8*bs.length = 1088+i) = decide (8*(bs.length-136) = i)
    by simp only [decide_eq_decide]; omega]
  rw [show decide (1088*(k+1+1)-1 = 1088+i) = decide (1088*(k+1)-1 = i)
    by simp only [decide_eq_decide]; omega]

private theorem chunk (bs : Bytes) (k j : Nat) (len : 136 ≤ bs.length) (small : j < 17) :
    cut (FormalEVM.EVM.Keccak.little (bs.take 136)) j = cut (pad bs (k+1)) j := by
  rw [little]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [cut,pad,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_or,
    Nat.testBit_two_pow,Ethereum.Crypto.Keccak256.testBit_ofBytes]
  by_cases lt : i < 64
  · simp only [List.getD,List.getElem?_take,ite_eq_left (show (64*j+i)/8 < 136 by omega),
      decide_eq_false (by omega : ¬8*bs.length = 64*j+i),
      decide_eq_false (by omega : ¬1088*(k+1+1)-1 = 64*j+i),Bool.or_false]
  · simp [lt]

private theorem mix (s a b : Nat) (h : a < 2^1088)
    (same : ∀ j, j < 17 → cut a j = cut b j) :
    project (FormalEVM.EVM.Keccak.permute (s ^^^ a)) = (project s).absorb b := by
  rw [projectPermute]
  unfold Lanes.absorb
  congr 1
  unfold project
  simp only [xor]
  rw [same 0 (by decide),
      same 1 (by decide),
      same 2 (by decide),
      same 3 (by decide),
      same 4 (by decide),
      same 5 (by decide),
      same 6 (by decide),
      same 7 (by decide),
      same 8 (by decide),
      same 9 (by decide),
      same 10 (by decide),
      same 11 (by decide),
      same 12 (by decide),
      same 13 (by decide),
      same 14 (by decide),
      same 15 (by decide),
      same 16 (by decide),
      high a h 17 (by decide),
      high a h 18 (by decide),
      high a h 19 (by decide),
      high a h 20 (by decide),
      high a h 21 (by decide),
      high a h 22 (by decide),
      high a h 23 (by decide),
      high a h 24 (by decide),Nat.xor_zero]
  simp only [Nat.xor_zero]
  rfl

private theorem suffix (bs : Bytes) (len : bs.length < 136) :
    let s := Ethereum.Crypto.Keccak256.ofBytes bs
    let a := s ||| 2^(8*bs.length)
    s < 2^(8*bs.length) ∧ a < 2^1087 ∧ (a ||| 2^1087) < 2^1088 := by
  have hi : 2^(8*bs.length) < 2^1087 :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have bits := littleLimit bs
  have bound := Nat.or_lt_two_pow (Nat.lt_trans bits hi) hi
  exact ⟨bits,bound,Nat.or_lt_two_pow (Nat.lt_trans bound (by decide)) (by decide)⟩

theorem blocks (bs : Bytes) (k s : Nat) (len : bs.length / 136 = k) :
    project (FormalEVM.EVM.Keccak.absorb k bs s) =
      Ethereum.Crypto.Keccak256.absorbBlocks (project s) (pad bs k) (k+1) := by
  induction k generalizing s bs with
  | zero =>
    obtain ⟨bits,bound,lim⟩ := suffix bs (by omega)
    rw [FormalEVM.EVM.Keccak.absorb,little,Nat.one_shiftLeft,
      Nat.one_shiftLeft,Nat.xor_assoc s,Nat.xor_assoc s,
      nonoverlap bits,nonoverlap bound]
    exact mix s (pad bs 0) (pad bs 0) lim (fun _ _ => rfl)
  | succ k ih =>
    have length : 136 ≤ bs.length := by omega
    rw [FormalEVM.EVM.Keccak.absorb,ih _ _ (by rw [List.length_drop]; omega),
      mix _ _ _ _ (chunk bs k · length),Ethereum.Crypto.Keccak256.absorbBlocks,
      ←tail bs k length]
    · rfl
    · rw [little]
      have limit := littleLimit (bs.take 136)
      rw [List.length_take,Nat.min_eq_left length] at limit
      exact limit

end FormalEVM.Bridge.Keccak
