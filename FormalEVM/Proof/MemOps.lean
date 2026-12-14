import FormalEVM.EVM.Machine

namespace FormalEVM.EVM
variable {m data : Bytes} {off n pc x : Nat} {xs : List Nat} {i : Input} {code : Bytes}

theorem paidMemory (fits : off + n ≤ m.length) : expand m off n = 0 := by
  unfold expand
  split
  · rfl
  apply Nat.sub_eq_zero_of_le
  have bound : words (off+n) ≤ words m.length := by unfold words; omega
  have squares : words (off+n)^2 ≤ words m.length^2 := by
    rw [Nat.pow_two,Nat.pow_two]; exact Nat.mul_le_mul bound bound
  unfold memCost
  omega

theorem sliceTaken (fits : off + n ≤ m.length) : slice m off n = (m.drop off).take n := by
  have size : ((m.drop off).take n).length = n := by simp; omega
  simp [slice,size]

theorem reload (fits : off + 32 ≤ m.length) : put m off (slice m off 32) = m := by
  have size : ((m.drop off).take 32).length = 32 := by simp; omega
  have nonempty : ((m.drop off).take 32).isEmpty = false := by
    cases eq : (m.drop off).take 32
    · rw [eq] at size; contradiction
    · rfl
  rw [sliceTaken fits,put,nonempty,ite_eq_right (by decide),sliceTaken (by omega),List.drop_zero,
      size,←List.drop_drop,List.append_assoc,List.take_append_drop,List.take_append_drop]

theorem loadPaid (op : (code[pc]?.getD 0).toNat = 0x51) (fits : off + 32 ≤ m.length)
    (known : read 32 (m.drop off) = x) :
    step code i ⟨pc,off::xs,m⟩ = .next 3 ⟨pc+1,x::xs,m⟩ := by
  simp only [step,op,paidMemory fits,known,reload fits]

theorem storePaid (op : (code[pc]?.getD 0).toNat = 0x52) (fits : off + 32 ≤ m.length)
    (known : put m off (write 32 x) = data) :
    step code i ⟨pc,off::x::xs,m⟩ = .next 3 ⟨pc+1,xs,data⟩ := by
  simp only [step,op,paidMemory fits,known]

theorem putPrefix {left : Bytes} (len : left.length = off)
    (fits : off + 32 ≤ m.length) :
    put (left ++ m.drop off) off (write 32 x) = (left ++ write 32 x) ++ m.drop (off+32) := by
  have use : off + 32 ≤ (left ++ m.drop off).length := by simp [len]; omega
  have head : (left ++ m.drop off).take off = left := by rw [←len,List.take_left]
  have tail : (left ++ m.drop off).drop (off+32) = m.drop (off+32) := by
    rw [←List.drop_drop,←len,List.drop_left,List.drop_drop]
  rw [put,show (write 32 x).isEmpty = false from rfl,ite_eq_right (by decide),write_length,sliceTaken (by omega),List.drop_zero,head,tail]

end FormalEVM.EVM
