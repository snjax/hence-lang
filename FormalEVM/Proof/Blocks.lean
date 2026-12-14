import FormalEVM.Proof.Segments

namespace FormalEVM.EVM.Storage
variable {code : Bytes} {i : Input} {e : Env} {s : State}
         {pc dest g x offset n value key : Nat} {stk : List Nat} {mem mem' : Bytes}

theorem jump (op : (code[pc]?.getD 0).toNat = 0x56)
    (dst : dest ∈ jumpdests code) :
    step code i e ⟨pc,dest::stk,mem⟩ s = .next 8 0 ⟨dest,stk,mem⟩ s := by
  apply step_next
  simp only [EVM.step,op,ite_eq_left dst]

theorem branchFlag {cond : Prop} [Decidable cond]
    (op : (code[pc]?.getD 0).toNat = 0x57)
    (dst : dest ∈ jumpdests code) :
    step code i e ⟨pc,dest::flag cond::stk,mem⟩ s =
      .next 10 0 ⟨if cond then dest else pc+1,stk,mem⟩ s := by
  apply step_next
  simp only [EVM.step,op,ite_eq_left dst]
  by_cases h : cond <;> simp [flag,h]

theorem branchWord {word : Nat} (op : (code[pc]?.getD 0).toNat = 0x57)
    (dst : dest ∈ jumpdests code) :
    step code i e ⟨pc,dest::word::stk,mem⟩ s =
      .next 10 0 ⟨if word = 0 then pc+1 else dest,stk,mem⟩ s := by
  apply step_next
  simp only [EVM.step,op,ite_eq_left dst]
  by_cases h : word = 0 <;> simp only [h,ite_true,ite_false]

theorem mstore (op : (code[pc]?.getD 0).toNat = 0x52)
    (len : mem.length = n) (price : 3 + (memCost (offset+32) - memCost n) = g)
    (data : put mem offset (write 32 x) = mem') :
    step code i e ⟨pc,offset::x::stk,mem⟩ s = .next g 0 ⟨pc+1,stk,mem'⟩ s := by
  apply step_next
  simp only [EVM.step,op]
  change EVM.Action.next (3 + (memCost (offset+32) - memCost mem.length)) _ = _
  rw [len,price,data]

theorem hashPair {a b : Nat} (op : (code[pc]?.getD 0).toNat = 0x20) :
    step code i e ⟨pc,0::64::stk,write 32 a ++ write 32 b⟩ s =
      .next 42 0 ⟨pc+1,keccak (write 32 a ++ write 32 b)::stk,write 32 a ++ write 32 b⟩ s := by
  simp only [step,EVM.step,op]
  let m := write 32 a ++ write 32 b
  change Storage.Action.next (30+6*words 64+expand m 0 64) 0
    ⟨pc+1,keccak (slice m 0 64)::stk,extend m 0 64⟩ s = _
  have len : m.length = 64 := by simp [m]
  have charge : 30+6*words 64+expand m 0 64 = 42 := by
    rw [expand,len]; decide +kernel
  rw [charge,show slice m 0 64 = m by simp [slice,len,List.take_of_length_le],
      show extend m 0 64 = m by simp [extend,len]]

def writePrice (s : State) (e : Env) (key value : Nat) :=
  sstoreCost (s.warm key) (e.original key) (s.current key) value

theorem writeStep (op : (code[pc]?.getD 0).toNat = 0x55) (w : e.static = false)
    (small : stk.length ≤ 1024) :
    Path code i e ⟨pc,key::value::stk,mem⟩ s (writePrice s e key value)
      (max 2301 (writePrice s e key value)) ⟨pc+1,stk,mem⟩ (s.store e key value) := by
  apply guarded
  · simp only [step,EVM.step,op]
    change (if e.static then Storage.Action.exception else Storage.Action.next _ _ _ _) = _
    rw [ite_eq_right (by simp [w])]
    rfl
  · constructor
    · unfold writePrice sstoreCost
      repeat (first | omega | split)
    · exact small

theorem staticWrite (op : (code[pc]?.getD 0).toNat = 0x55) (w : e.static = true) :
    step code i e ⟨pc,key::value::stk,mem⟩ s = .exception := by
  simp only [step,EVM.step,op]
  change (if e.static then Storage.Action.exception else _) = _
  rw [ite_eq_left w]

theorem loadStep (op : (code[pc]?.getD 0).toNat = 0x54) (small : stk.length < 1024) :
    Plain code i e ⟨pc,key::stk,mem⟩ s (sloadCost (s.warm key))
      ⟨pc+1,s.current key::stk,mem⟩ (s.touch key) := by
  apply one
  · simp only [step,EVM.step,op]
    rfl
  · exact ⟨by unfold sloadCost; split <;> decide,small⟩

end FormalEVM.EVM.Storage
