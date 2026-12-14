import FormalEVM.V1.Code

namespace FormalEVM.V1.Prepare
open EVM
set_option maxRecDepth 12000

variable {pc offset v g n : Nat} {xs : List Nat} {m m' : Bytes} {i : Input}

theorem push4 (op : (code[pc]?.getD 0).toNat = 0x63)
    (bytes : EVM.read 4 (code.drop (pc+1)) = v) :
    step code i ⟨pc,xs,m⟩ = .next 3 ⟨pc+5,v::xs,m⟩ := by
  simp only [step,op]
  rw [←bytes]
  rfl

theorem store (op : (code[pc]?.getD 0).toNat = 0x52)
    (len : m.length = n) (price : 3 + (memCost (offset+32) - memCost n) = g)
    (data : put m offset (write 32 v) = m') :
    step code i ⟨pc,offset::v::xs,m⟩ = .next g ⟨pc+1,xs,m'⟩ := by
  simp only [step,op,expand,len,data]
  rw [←price]; rfl

theorem appendWord (len : m.length = offset) : put m offset (write 32 v) = m ++ write 32 v := by
  have wrote : (write 32 v).isEmpty = false := rfl
  rw [put,wrote,←len]
  simp [slice]

theorem replaceWord (left right : Bytes) (x : Nat) (len : left.length = offset)
    (before : m = left ++ write 32 x ++ right) (after : m' = left ++ write 32 v ++ right) :
    put m offset (write 32 v) = m' := by
  have wrote : (write 32 v).isEmpty = false := rfl
  have drop : (left ++ write 32 x ++ right).drop (offset+32) = right := by
    simpa only [List.length_append,len,write_length] using
      List.drop_left (l₁ := left ++ write 32 x) (l₂ := right)
  have take : (left ++ write 32 x ++ right).take offset = left := by
    rw [List.append_assoc,←len,List.take_left]
  rw [put,wrote,before,after,write_length,drop]
  simp [slice,len]

end FormalEVM.V1.Prepare
