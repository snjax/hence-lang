import StaticStep
import FormalEVM.Proof.LibraryCall

namespace FormalEVM.Bridge.Pure.Static
open Ethereum (State UInt256 AccountAddress)
open FormalEVM.EVM
open FormalEVM.Proof.LibraryCall (mem buffer)

/-- The local continuation materializes all three words in the return buffer.
    In EVMLean the high 28 zeroes are implicit until read. -/
theorem copied (m : ByteArray) (raw out : Bytes) (h : m.data.toList = mem raw)
    (width : out = [] ∨ out.length = 32) :
    let o := packed out
    let n := min (⟨32⟩ : UInt256) (UInt256.ofNat o.size)
    (o.write 0 m 0 n.toNat).data.toList ++ List.replicate 28 0 =
      put (buffer raw) 0 (out.take 32) := by
  dsimp only
  have grown : buffer raw = m.data.toList ++ List.replicate 28 0 := by
    rw [h, Proof.LibraryCall.mem_eq, Proof.LibraryCall.buffer_eq]
  rw [grown]
  rcases width with rfl | width
  · rfl
  have n : (packed out).size = 32 := by rw [← ByteArray.length_toList, packed_list, width]
  have old : m.size = 68 := by rw [← ByteArray.length_toList, h, Proof.LibraryCall.mem_length]
  have n' : (min (⟨32⟩ : UInt256) (UInt256.ofNat (packed out).size)).toNat = 32 := by
    rw [n]
    decide
  have full : out.isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (by intro empty; rw [empty] at width; contradiction)
  have zeros : ByteArray.zeroes 0 = .empty := rfl
  rw [n',List.take_of_length_le width.le]
  simp only [ByteArray.write, n, old, Nat.sub_zero, Nat.zero_add, zeros,
    show ¬ (32:Nat) = 0 from by decide, show ¬ (0:Nat) ≥ 32 from by decide, ↓reduceIte,
    min_self, show min 68 32 = (32:Nat) from by decide,Nat.sub_self,
    ByteArray.copySlice_eq_append,ByteArray.toList_data_append,ByteArray.toList_extract,
    packed_list, put,full,Bool.false_eq_true, width,
    List.drop_append, List.drop_zero, List.take_zero, List.nil_append]
  simp [slice,n,old,List.take_of_length_le width.le]

theorem addrWord (a : World.Address) :
    AccountAddress.ofUInt256 (UInt256.ofNat a.val) = a := by
  have small : a.val < 2^256 := Nat.lt_trans a.isLt (by decide)
  apply Fin.ext
  change a.val % 2^256 % 2^160 % 2^160 = a.val
  rw [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt a.isLt]

theorem ordinary {a : World.Address} (notPre : World.Calls.precompile a = false) :
    a ∉ Ethereum.π .cancun := by
  suffices ∀ x : AccountAddress, (1 ≤ x.val → 10 < x.val) → x ∉ Ethereum.π .cancun by
    apply this a
    simpa [World.Calls.precompile] using notPre
  intro x outside
  change x ∉ Std.ExtTreeSet.ofList ([1,2,3,4,5,6,7,8,9,10] : List AccountAddress) compare
  rw [Std.ExtTreeSet.mem_ofList]
  simp only [List.contains_iff_mem, List.mem_cons, List.not_mem_nil]
  rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|absurd)
  all_goals contradiction

end FormalEVM.Bridge.Pure.Static
