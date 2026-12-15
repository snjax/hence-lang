import FormalEVM.EVM.Machine

/-! Rewrite aligned full-word stores without reducing byte-by-byte list operations. -/
namespace FormalEVM.Proof.WordStore
open EVM
set_option maxRecDepth 12000
variable {offset v : Nat} {m m' : Bytes}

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

end FormalEVM.Proof.WordStore
