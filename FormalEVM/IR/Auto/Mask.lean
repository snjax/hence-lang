import FormalEVM.IR.Auto.Fused

namespace FormalEVM.IR.Auto.Compact
open EVM Region

/-- Compute the first four bytes on every input. Multiplication by the
    zero-value flag maps paid calls to selector zero. The router separately
    checks that no exposed method has this selector. -/
def maskEntry (c : Bytes) :=
  sees c 0 [.op 0x5f,.op 0x35,.lit 1 224,.op 0x1c,.op 0x34,.op 0x15,.op 0x02]

theorem masked {c : Bytes} {i : Input} (h : maskEntry c = true) :
    Path c i {} 21 ⟨8,[if i.value = 0 then sig i else 0],[]⟩ := by
  simp only [maskEntry,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨a,b,⟨d,v⟩,f,g,j,k,_⟩ := h
  refine Path.first (g := 2) (b := ⟨1,[0],[]⟩) ?_ (by simp) ?_
  · simp only [step,a]
  refine Path.first (g := 3) (b := ⟨2,[read 32 i.data],[]⟩) ?_ (by simp) ?_
  · simp only [step,b]; rfl
  refine Path.first (g := 3) (b := ⟨4,[224,read 32 i.data],[]⟩)
    (Proof.Steps.push1 d v) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨5,[sig i],[]⟩) ?_ (by simp) ?_
  · unfold sig
    rw [← selector]
    simp only [step,f]
  refine Path.first (g := 2) (b := ⟨6,[i.value,sig i],[]⟩) ?_ (by simp) ?_
  · simp only [step,g]
  refine Path.first (g := 3) (b := ⟨7,[flag (i.value = 0),sig i],[]⟩) ?_ (by simp) ?_
  · simp only [step,j]
  refine Path.first (g := 5) ?_ (by simp) (.refl _)
  have small : sig i < modulus := Nat.lt_trans (show sig i < 2^32 from read_lt 4 _) (by decide)
  by_cases z : i.value = 0 <;> simp [step,k,flag,z,Nat.mod_eq_of_lt small]

end FormalEVM.IR.Auto.Compact
