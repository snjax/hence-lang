import FormalEVM.IR.Dispatch

namespace FormalEVM.IR.Region.Compact
open EVM

variable {c : Bytes} {dest : Nat} {i : Input}

/-- The first four bytes reject any value. Only free calls fetch the selector. -/
def entry (c : Bytes) (dest : Nat) :=
  sees c 0 [.op 0x34,.lit 1 dest,.op 0x57,.op 0x5f,.op 0x35,.lit 1 224,.op 0x1c]

private theorem guardValue (h : entry c dest = true) (bad : reject c dest = true) :
    Path c i {} 15 ⟨if i.value = 0 then 4 else dest,[],[]⟩ := by
  simp only [entry,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨a,⟨b,v⟩,j,_⟩ := h
  have valid := of_decide_eq_true (Bool.and_eq_true_iff.mp bad).2
  refine Path.first (g := 2) (b := ⟨1,[i.value],[]⟩) ?_ (by simp) ?_
  · simp only [step,a]
  refine Path.first (Proof.Steps.push1 b v) (by simp) ?_
  exact Path.first (Proof.Steps.conditional j valid) (by simp) (.refl _)

/-- Empty revert after 20 gas, with exceptional rollback at every lower budget. -/
theorem nonpayable (h : entry c dest = true) (bad : reject c dest = true)
    (nz : i.value ≠ 0) (e : Storage.Env) (s : Storage.State) (gas : Nat) :
    Storage.run c i e gas s = denied s 20 gas := by
  have p := guardValue (i := i) h bad
  rw [ite_eq_right nz] at p
  exact abort bad (by simp) (Storage.Path.ofPure p) gas

theorem entered (h : entry c dest = true) (bad : reject c dest = true) (zero : i.value = 0) :
    Path c i {} 26 ⟨9,[sig i],[]⟩ := by
  have p := guardValue (i := i) h bad
  rw [ite_eq_left zero] at p
  simp only [entry,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨_,_,_,a,b,⟨d,v⟩,f,_⟩ := h
  refine Path.trans p (extra := 11) ?_
  refine Path.first (g := 2) (b := ⟨5,[0],[]⟩) ?_ (by simp) ?_
  · simp only [step,a]
  refine Path.first (g := 3) (b := ⟨6,[read 32 i.data],[]⟩) ?_ (by simp) ?_
  · simp only [step,b]; rfl
  refine Path.first (g := 3) (b := ⟨8,[224,read 32 i.data],[]⟩)
    (Proof.Steps.push1 d v) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨9,[sig i],[]⟩) ?_ (by simp) (.refl _)
  unfold sig
  rw [← selector]
  simp only [step,f]

end FormalEVM.IR.Region.Compact
