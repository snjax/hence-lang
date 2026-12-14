import FormalEVM.Proof.Account.Proxy.Code

namespace FormalEVM.Proof.Account.Proxy
open EVM
set_option maxRecDepth 8000
set_option maxHeartbeats 350000

variable {code : Bytes} {i : Input} {pc a : Nat} {s : List Nat} {mem : Bytes}

theorem push1 (op : (code[pc]?.getD 0).toNat = 0x60) (arg : read 1 (code.drop (pc+1)) = a) :
    step code i ⟨pc,s,mem⟩ = .next 3 ⟨pc+2,a::s,mem⟩ := by
  simp only [step,op]
  rw [← arg]
  rfl

theorem push4 (op : (code[pc]?.getD 0).toNat = 0x63) (arg : read 4 (code.drop (pc+1)) = a) :
    step code i ⟨pc,s,mem⟩ = .next 3 ⟨pc+5,a::s,mem⟩ := by
  simp only [step,op]
  rw [← arg]
  rfl

theorem push20 (op : (code[pc]?.getD 0).toNat = 0x73) (arg : read 20 (code.drop (pc+1)) = a) :
    step code i ⟨pc,s,mem⟩ = .next 3 ⟨pc+21,a::s,mem⟩ := by
  simp only [step,op]
  rw [← arg]
  rfl

theorem conditional {x : Nat} (op : (code[pc]?.getD 0).toNat = 0x57)
    (dst : a ∈ jumpdests code) :
    step code i ⟨pc,a::x::s,mem⟩ = .next 10 ⟨if x = 0 then pc+1 else a,s,mem⟩ := by
  simp only [step,op,ite_eq_left dst]
  split <;> rfl

end FormalEVM.Proof.Account.Proxy
