import Hence.Proof.WordStore
import Hence.V1.Code

namespace Hence.V1.Prepare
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

export Hence.Proof.WordStore (appendWord replaceWord)

end Hence.V1.Prepare
