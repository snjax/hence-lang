import Permute

open private FormalEVM.EVM.Keccak.little
  FormalEVM.EVM.Keccak.permute
  from FormalEVM.EVM.Keccak
open private Ethereum.Crypto.Keccak256.ofBytes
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

private theorem final (data : Bytes) (len : data.length = 64) :
    let s := Ethereum.Crypto.Keccak256.ofBytes data
    0 ^^^ FormalEVM.EVM.Keccak.little data ^^^ (1 <<< (8 * data.length)) ^^^ (1 <<< 1087) =
      s ||| 2^512 ||| 2^1087 := by
  have lim := littleLimit data
  rw [len] at lim
  have hi : Ethereum.Crypto.Keccak256.ofBytes data ||| 2^512 < 2^1087 :=
    Nat.or_lt_two_pow (Nat.lt_trans lim (by decide)) (by decide)
  rw [little,Nat.zero_xor,len,Nat.one_shiftLeft,Nat.one_shiftLeft,nonoverlap lim,nonoverlap hi]

theorem absorb (input : ByteArray) (size : input.size = 64) :
    project (FormalEVM.EVM.Keccak.absorb (input.data.toList.length/136) input.data.toList 0) =
      Ethereum.Crypto.Keccak256.absorbBlocks Lanes.zero
        (Ethereum.Crypto.Keccak256.padded input (input.size / Ethereum.Crypto.Keccak256.rateBytes + 1)) (input.size / Ethereum.Crypto.Keccak256.rateBytes + 1) := by
  have length : input.data.toList.length = 64 := by rw [ByteArray.length_toList,size]
  have limit := littleLimit input.data.toList
  rw [length] at limit
  rw [show input.data.toList.length / 136 = 0 by rw [length],FormalEVM.EVM.Keccak.absorb,final _ length]
  rw [projectAbsorb]
  · rw [size,Ethereum.Crypto.Keccak256.padded,size]
    rfl
  · exact Nat.or_lt_two_pow (Nat.or_lt_two_pow
      (Nat.lt_trans limit (by decide)) (by decide)) (by decide)

end FormalEVM.Bridge.Keccak
