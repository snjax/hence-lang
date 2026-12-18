import FormalEVM.IR.Region.Suffix

namespace FormalEVM.EVM
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- Once length checks have consumed the visible prefix, a single step
    cannot observe any suffix. A load must fit wholly in that prefix. -/
theorem step_append (code : Bytes) (i : Input) (f : Frame) (bs : Bytes)
    (noLength : (code[f.pc]?.getD 0).toNat ≠ 0x36)
    (bounded : ∀ x xs, (code[f.pc]?.getD 0).toNat = 0x35 → f.stack = x::xs →
      x + 32 ≤ i.data.length) :
    step code {i with data := i.data ++ bs} f = step code i f := by
  by_cases op : (code[f.pc]?.getD 0).toNat = 0x35
  · unfold step
    dsimp only
    rw [op]
    cases st : f.stack with
    | nil => rfl
    | cons x xs =>
      have h := bounded x xs op st
      simp only [List.drop_append_of_le_length (by omega : x ≤ i.data.length),
        IR.Region.readAppend bs (show 32 ≤ (i.data.drop x).length by rw [List.length_drop]; omega)]
  unfold step
  dsimp only
  split <;> first | contradiction | rfl

namespace Storage
theorem step_append (code : Bytes) (i : Input) (e : Env) (f : Frame) (s : State)
    (bs : Bytes) (noLength : (code[f.pc]?.getD 0).toNat ≠ 0x36)
    (bounded : ∀ x xs, (code[f.pc]?.getD 0).toNat = 0x35 → f.stack = x::xs →
      x + 32 ≤ i.data.length) :
    step code {i with data := i.data ++ bs} e f s = step code i e f s := by
  unfold step
  rw [EVM.step_append code i f bs noLength bounded]

end Storage
end FormalEVM.EVM
