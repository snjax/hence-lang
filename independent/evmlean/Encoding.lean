import Frame
import Ethereum.RLPDecode

/-! Big-endian reads and writes in the two models. Both paths through EVMLean's
    CALLDATALOAD are covered, including offsets outside machine-sized indices. -/
namespace FormalEVM.Bridge.Pure
open Ethereum (State UInt256)
open FormalEVM.EVM

private theorem append (xs ys : Bytes) :
    Ethereum.fromBytes' (xs ++ ys) = Ethereum.fromBytes' xs +
      256 ^ xs.length * Ethereum.fromBytes' ys := by
  induction xs with
  | nil => simp [Ethereum.fromBytes']
  | cons b bs ih =>
    simp only [List.cons_append, Ethereum.fromBytes', ih, List.length_cons, show 256 ^ (bs.length+1) = 256 * 256^bs.length from Nat.pow_succ',
      Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    rfl

private theorem decodeList (bs : Bytes) :
    Ethereum.fromBytes' bs.reverse = FormalEVM.EVM.read bs.length bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons, append, ih, List.length_reverse, List.length_cons, FormalEVM.EVM.read,
      List.headD_cons,List.tail_cons,Nat.add_comm,Nat.mul_comm]
    simp only [Ethereum.fromBytes', Nat.mul_zero,Nat.add_zero]
    rfl

theorem written (x : UInt256) : x.toByteArray.data.toList = write 32 x.toNat := by
  let b : ByteArray := ⟨(write 32 x.toNat).toArray⟩
  have data : b.data.toList = write 32 x.toNat := by simp [b]
  have size : b.size = 32 := by rw [← ByteArray.length_toList, data, write_length]
  have back : Ethereum.fromByteArrayBigEndian b = x.toNat := by
    rw [Ethereum.fromByteArrayBigEndian_eq,decodeList,data,write_length,read_write]
    exact Nat.mod_eq_of_lt (Word.fits _)
  have padded := Ethereum.pad_BE_fromByteArrayBigEndian size
  rw [back] at padded
  unfold UInt256.toByteArray
  rw [padded,data]

theorem padded (b : ByteArray) (off n : Nat) :
    (b.readWithPadding off n).data.toList = slice b.data.toList off n := by
  have eq : (b.readWithoutPadding off n).data.toList = (b.data.toList.drop off).take n := by
    unfold ByteArray.readWithoutPadding
    split
    next far =>
      rw [List.drop_eq_nil_of_le (by rw [ByteArray.length_toList]; exact far)]
      simp
    next =>
      rw [ByteArray.toList_extract, Nat.add_sub_cancel_left]
      by_cases h : n ≤ b.size
      · rw [min_eq_left h]
      · rw [List.take_of_length_le, List.take_of_length_le]
        all_goals rw [List.length_drop,ByteArray.length_toList]; omega
  unfold ByteArray.readWithPadding slice
  rw [ByteArray.toList_data_append, ByteArray.toList_zeroes, ← ByteArray.length_toList,eq]

theorem bytes (b : ByteArray) (off n : Nat) :
    (b.readBytes off n).data.toList = slice b.data.toList off n := by
  unfold ByteArray.readBytes slice
  rw [ByteArray.toList_data_append, ByteArray.toList_zeroes, ← ByteArray.length_toList]
  split
  · rw [ByteArray.copySlice_eq_append]
    simp
  · simp [ByteArray.toList_eq_data_toList]

private theorem padded_read (n : Nat) (bs : Bytes) :
    FormalEVM.EVM.read n (slice bs 0 n) = FormalEVM.EVM.read n bs := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih =>
    cases bs with
    | nil =>
      rw [FormalEVM.EVM.read,FormalEVM.EVM.read, show (slice [] 0 (n+1)) = 0 :: slice [] 0 n from by
        simp [slice,List.replicate_succ], List.tail_cons, ih, List.headD_cons]
      rfl
    | cons b bs =>
      rw [FormalEVM.EVM.read, FormalEVM.EVM.read, show (slice (b::bs) 0 (n+1)) = b :: slice bs 0 n from by
        simp [slice], List.tail_cons, ih, List.headD_cons]
      rfl

theorem slice_length (bs : Bytes) (off n : Nat) : (slice bs off n).length = n := by
  simp only [slice, List.length_append,List.length_take,List.length_drop,List.length_replicate]
  omega

theorem decoded {b : ByteArray} {bs : Bytes} {off n : Nat}
    (len : n ≤ 32) (data : b.data.toList = slice bs off n) :
    (Ethereum.uInt256OfByteArray b).toNat = FormalEVM.EVM.read n (bs.drop off) := by
  unfold Ethereum.uInt256OfByteArray
  rw [decodeList,data,slice_length,
    show slice bs off n = slice (bs.drop off) 0 n from by simp [slice],padded_read]
  apply Nat.mod_eq_of_lt
  exact Nat.lt_of_lt_of_le (read_lt _ _) (Nat.pow_le_pow_right (by decide : 0 < 256) len)

theorem stored (src : ByteArray) (n : Nat) (len : src.size = n) :
    (src.write 0 .empty 0 n).data.toList = src.data.toList := by
  subst n
  by_cases zero : src.size = 0
  · rw [ByteArray.size_eq_zero_iff.mp zero]; rfl
  simp only [ByteArray.write, zero, ↓reduceIte, ge_iff_le,
    show ¬ src.size ≤ 0 by omega, Nat.sub_zero, min_self]
  rw [ByteArray.copySlice_eq_append]
  simp [List.take_of_length_le]

end FormalEVM.Bridge.Pure
