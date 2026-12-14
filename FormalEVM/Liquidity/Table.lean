import FormalEVM.Liquidity.Code
import FormalEVM.Proof.Router

namespace FormalEVM.Liquidity
open EVM
set_option maxRecDepth 12000
set_option maxHeartbeats 800000

def table := read 32 (code.drop 13)
def slot (s : Nat) := 31 &&& (s >>> 23)
def entry (idx : Nat) := (byteAt idx table <<< 1) % modulus
def sig (i : Input) := read 4 i.data

theorem index (s : Nat) : slot s < 32 := Nat.lt_of_le_of_lt Nat.and_le_left (by decide)

theorem safe : ∀ idx : Fin 32, entry idx.val ∈ jumpdests code := by
  rw [destinations]
  decide +kernel

private theorem shift55 (i : Input) (v s : Nat) :
    step code i ⟨55,[1,v,s],[]⟩ = .next 3 ⟨56,[(v <<< 1)%modulus,s],[]⟩ := by
  change Action.next 3 ⟨56,[(if 1 < 256 then (v <<< 1)%modulus else 0),s],[]⟩ = _
  rw [ite_eq_left (by decide)]

private theorem jump56 (i : Input) (pc s : Nat) (h : pc ∈ jumpdests code) :
    step code i ⟨56,[pc,s],[]⟩ = .next 8 ⟨pc,[s],[]⟩ := by
  change (if pc ∈ jumpdests code then Action.next 8 ⟨pc,[s],[]⟩ else .exception) = _
  rw [ite_eq_left h]

theorem tablePath (i : Input) :
    Path code i ⟨7,[],[]⟩ 46 ⟨entry (slot (sig i)),[sig i],[]⟩ := by
  refine Path.first (g := 2) (b := ⟨8,[0],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨9,[read 32 (i.data.drop 0)],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨11,[224,read 32 (i.data.drop 0)],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨12,[read 32 (i.data.drop 0) >>> 224],[]⟩) (by rfl) (by simp) ?_
  rw [List.drop_zero, selector]
  refine Path.first (g := 3) (b := ⟨45,[table,sig i],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨46,[sig i,table,sig i],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨48,[23,sig i,table,sig i],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨49,[sig i >>> 23,table,sig i],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨51,[31,sig i >>> 23,table,sig i],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨52,[slot (sig i),table,sig i],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨53,[byteAt (slot (sig i)) table,sig i],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨55,[1,byteAt (slot (sig i)) table,sig i],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨56,[entry (slot (sig i)),sig i],[]⟩) (shift55 i (byteAt (slot (sig i)) table) (sig i)) (by simp) ?_
  exact Path.cons (jump56 i _ _ (safe ⟨_,index _⟩)) (by simp) (.refl _)

end FormalEVM.Liquidity
