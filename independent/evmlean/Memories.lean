import Stateful

namespace FormalEVM.Bridge.Slots
open Ethereum (State UInt256 Account)
open FormalEVM.EVM

variable {xs ys : Bytes}

theorem offset (x : Bytes) {o n k : Nat} (lt : k < n) :
    (slice x o n)[k]?.getD 0 = x[o+k]?.getD 0 := by
  simp only [slice,List.getElem?_append,List.getElem?_take,List.getElem?_drop,lt,
    ↓reduceIte,List.length_take,List.length_drop,List.getElem?_replicate]
  split
  · rfl
  next far =>
    rw [List.getElem?_eq_none (by omega : x.length ≤ o+k)]
    split <;> rfl

theorem SameBytes.slices (h : SameBytes xs ys) (o n : Nat) : slice xs o n = slice ys o n := by
  apply List.ext_getElem (by rw [Pure.slice_length,Pure.slice_length])
  intro k hx hy
  have lt : k < n := by rw [Pure.slice_length] at hx; exact hx
  have eq := (offset xs (o:=o) lt).trans ((h (o+k)).trans (offset ys (o:=o) lt).symm)
  rw [List.getElem?_eq_getElem hx,List.getElem?_eq_getElem hy] at eq
  exact eq

theorem SameBytes.extend (h : SameBytes xs ys) (o n : Nat) :
    SameBytes xs (Storage.extend ys o n) := by
  intro k
  rw [h]
  unfold Storage.extend
  split
  · rfl
  rw [List.getElem?_append]
  split
  · rfl
  next far =>
    rw [List.getElem?_eq_none (Nat.le_of_not_gt far),List.getElem?_replicate]
    split <;> rfl

theorem SameBytes.put (h : SameBytes xs ys) (o : Nat) (d : Bytes) :
    SameBytes (FormalEVM.EVM.put xs o d) (FormalEVM.EVM.put ys o d) := by
  unfold FormalEVM.EVM.put
  split
  · exact h
  intro k
  rw [h.slices]
  simp only [List.getElem?_append, List.getElem?_drop]
  split <;> first | rfl | exact h _

theorem writeBytes (b raw : ByteArray) {src n : Nat} (o : Nat)
    (size : b.size - src = n) (pos : 0 < n) :
    (b.write src raw o n).data.toList = put raw.data.toList o (b.data.toList.drop src) := by
  have le : src < b.size := by omega
  have left : min raw.size (o+n) - (o+n) = 0 := by omega
  simp only [ByteArray.write,Nat.ne_of_gt pos, ↓reduceIte,ge_iff_le, Nat.not_le_of_gt le, size,
    min_self,left,Nat.add_zero,ByteArray.copySlice_eq_append]
  simp only [ByteArray.toList_data_append,ByteArray.toList_extract,
    ByteArray.toList_zeroes, List.replicate_zero,List.append_nil,
    List.length_drop, List.drop_zero,
    put, List.isEmpty_iff, List.drop_eq_nil_iff, ByteArray.length_toList, Nat.not_le_of_gt le, ↓reduceIte]
  have zeroes (k : Nat) : (ByteArray.zeroes k).size = k := by
    rw [← ByteArray.length_toList,ByteArray.toList_zeroes,List.length_replicate]
  have take : (b.data.toList.drop src).take n = b.data.toList.drop src :=
    List.take_of_length_le (by rw [List.length_drop,ByteArray.length_toList,size])
  simp [slice,size,zeroes,take]
  by_cases h : o ≤ raw.size
  · simp only [min_eq_left h,Nat.sub_eq_zero_of_le h,Nat.sub_self,List.replicate_zero,
      List.append_nil,List.nil_append,Nat.add_zero,List.take_of_length_le (by
        rw [List.length_drop,ByteArray.length_toList] : (raw.data.toList.drop (o+n)).length ≤ raw.size-(o+n))]
  · have span : raw.size+(o-raw.size) = o := by omega
    rw [List.take_of_length_le (by
      rw [List.length_append,ByteArray.length_toList,List.length_replicate,span])]
    rw [List.take_of_length_le (by rw [ByteArray.length_toList]; omega : raw.data.toList.length ≤ o)]
    rw [min_eq_right (by omega : raw.size ≤ o),span,List.drop_eq_nil_of_le (by
      rw [ByteArray.length_toList]; omega : raw.data.toList.length ≤ o+n)]
    simp

theorem putLength {bytes : Bytes} (nonempty : 0 < bytes.length) (x : Bytes) (o : Nat) :
    (put x o bytes).length = max x.length (o+bytes.length) := by
  simp only [put,List.isEmpty_iff,List.length_eq_zero_iff.symm,Nat.ne_of_gt nonempty,↓reduceIte,
    List.length_append,Pure.slice_length,List.length_drop]
  omega

theorem extendLength {o n : Nat} (nonempty : 0 < n) (x : Bytes) :
    (Storage.extend x o n).length = max x.length (o+n) := by
  unfold Storage.extend
  split
  · omega
  rw [List.length_append,List.length_replicate]; omega

open Ethereum.EVM (memoryExpansionCost)

theorem Mbound {off n x : Nat} (h : x ≤ 2^32) (ho : off < modulus) (hn : n < modulus) :
    Ethereum.MachineState.M (words x) off n < UInt256.size := by
  unfold modulus at *
  cases n <;> simp only [Ethereum.MachineState.M,words,UInt256.size] <;> omega

theorem Mwords {off n x : Nat} (nonempty : 0 < n) :
    Ethereum.MachineState.M (words x) off n = words (max x (off+n)) := by
  cases n
  · contradiction
  simp only [Ethereum.MachineState.M,words]
  omega

theorem expansion {m : Bytes} {a : UInt256}
    (active : a.toNat = words m.length) (bound : m.length ≤ 2^32)
    {off n : Nat} (ho : off < modulus) (hn : n < modulus) :
    Ethereum.EVM.Cₘ (.ofNat (Ethereum.MachineState.M a.toNat off n)) - Ethereum.EVM.Cₘ a =
      expand m off n := by
  simp only [Ethereum.EVM.Cₘ,active,UInt256.toNat_ofNat_of_lt (Mbound bound ho hn),
    expand,memCost,pow_two]
  cases n with
  | zero => simp [Ethereum.MachineState.M]
  | succ n =>
    rw [Mwords (by omega)]
    simp only [Nat.succ_ne_zero,↓reduceIte,GasConstants.Gmemory,Ethereum.EVM.Cₘ.QuadraticCeofficient]
    by_cases h : m.length ≤ off + (n+1)
    · rw [max_eq_right h]
    rw [max_eq_left (by omega),Nat.sub_self]
    have lt : words (off + (n+1)) ≤ words m.length := by unfold words; omega
    exact (Nat.sub_eq_zero_of_le (Nat.add_le_add (Nat.mul_le_mul_left _ lt)
      (Nat.div_le_div_right (Nat.mul_self_le_mul_self lt)))).symm

end FormalEVM.Bridge.Slots
