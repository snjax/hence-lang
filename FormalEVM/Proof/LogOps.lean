import FormalEVM.Proof.MemOps
import FormalEVM.Proof.Blocks

namespace FormalEVM.EVM.Storage
variable {code m : Bytes} {pc : Nat} {xs : List Nat} {i : Input} {e : Env} {s : State}

/-- Four indexed values and an empty body, independently of prior memory. -/
theorem logFour (tag a b c : Nat) (op : (code[pc]?.getD 0).toNat = 0xa4)
    (room : xs.length ≤ 1024) (rw : e.static = false) :
    Plain code i e ⟨pc,0::0::tag::a::b::c::xs,m⟩ s 1875 ⟨pc+1,xs,m⟩
      {s with logs := s.logs ++ [⟨e.self,[tag,a,b,c],[]⟩]} := by
  apply one _ (by exact ⟨by decide,room⟩)
  have fallback : EVM.step code i ⟨pc,0::0::tag::a::b::c::xs,m⟩ = .unsupported := by
    simp only [EVM.step,op]; rfl
  simp only [step,fallback,op,extra,rw,Bool.false_or,List.length_cons,
    show ¬ (xs.length+1+1+1+1 < 0xa4 - 0xa0) by omega]
  rfl

/-- A LOG3 with one ABI word, where the memory was paid for by the writer. -/
theorem logThree (tag a b : Nat) (op : (code[pc]?.getD 0).toNat = 0xa3)
    (room : xs.length ≤ 1024) (rw : e.static = false) (fits : 0+32 ≤ m.length) :
    Plain code i e ⟨pc,0::32::tag::a::b::xs,m⟩ s 1756 ⟨pc+1,xs,m⟩
      {s with logs := s.logs ++ [⟨e.self,[tag,a,b],slice m 0 32⟩]} := by
  apply one _ (by exact ⟨by decide,room⟩)
  have fallback : EVM.step code i ⟨pc,0::32::tag::a::b::xs,m⟩ = .unsupported := by
    simp only [EVM.step,op]; rfl
  simp only [step,fallback,op,extra,rw,Bool.false_or,List.length_cons,
    show ¬ (xs.length+1+1+1 < 0xa3 - 0xa0) by omega,paidMemory fits,extend,
    ite_eq_left (Or.inr fits : 32 = 0 ∨ 0+32 ≤ m.length)]
  rfl

end FormalEVM.EVM.Storage
