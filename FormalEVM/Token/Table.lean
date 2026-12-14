import FormalEVM.Token.Image
import FormalEVM.EVM.Path

namespace FormalEVM.Token
open EVM
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def table := read 32 (code.drop 6)
def slot (s : Nat) := s >>> 27
def entry (idx : Nat) := (byteAt idx table <<< 1) % modulus
def sig (i : Input) := read 4 i.data

theorem index (i : Input) : slot (sig i) < 32 := by
  have h : sig i < 2^32 := read_lt 4 _
  rw [slot,Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (by decide)]
  exact h

theorem destinations : jumpdests code =
    [718,711,671,615,604,591,490,402,362,318,282,252,232,219,190,136,120,110,
     97,85,79,70,61,52,48] := by decide +kernel

theorem safe : ∀ idx : Fin 32, entry idx.val ∈ jumpdests code := by
  rw [destinations]
  decide +kernel

theorem shift45 (i : Input) (v s : Nat) :
    step code i ⟨45,[1,v,s],[]⟩ = .next 3 ⟨46,[(v <<< 1)%modulus,s],[]⟩ := by
  change Action.next 3 ⟨46,[(if 1 < 256 then (v <<< 1)%modulus else 0),s],[]⟩ = _
  rw [ite_eq_left (by decide)]

theorem jump46 (i : Input) (pc s : Nat) (h : pc ∈ jumpdests code) :
    step code i ⟨46,[pc,s],[]⟩ = .next 8 ⟨pc,[s],[]⟩ := by
  change (if pc ∈ jumpdests code then Action.next 8 ⟨pc,[s],[]⟩ else .exception) = _
  rw [ite_eq_left h]

theorem tablePath (i : Input) :
    Path code i {} 40 ⟨entry (slot (sig i)),[sig i],[]⟩ := by
  refine Path.first (g := 2) (b := ⟨1,[0],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨2,[read 32 (i.data.drop 0)],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨4,[224,read 32 (i.data.drop 0)],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨5,[read 32 (i.data.drop 0) >>> 224],[]⟩) (by rfl) (by simp) ?_
  rw [List.drop_zero, selector]
  refine Path.first (g := 3) (b := ⟨38,[table,sig i],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨39,[sig i,table,sig i],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨41,[27,sig i,table,sig i],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨42,[slot (sig i),table,sig i],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨43,[byteAt (slot (sig i)) table,sig i],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨45,[1,byteAt (slot (sig i)) table,sig i],[]⟩) (by rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨46,[entry (slot (sig i)),sig i],[]⟩) (shift45 i (byteAt (slot (sig i)) table) (sig i)) (by simp) ?_
  exact Path.cons (jump46 i _ _ (safe ⟨_,index i⟩)) (by simp) (.refl _)

end FormalEVM.Token
