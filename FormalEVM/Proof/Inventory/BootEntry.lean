import FormalEVM.IR.Region

/- Reject attached value before the first write. A failing transaction pays
   no execution gas beyond the explicit prefix unless its budget is too low. -/
namespace FormalEVM.Proof.Inventory.Boot
open EVM IR.Region

def header (c : Bytes) :=
  sees c 0 [.op 0x34,.op 0x15,.lit 1 8,.op 0x57,.op 0x5f,.op 0x5f,.op 0xfd,.op 0x5b] &&
  decide (8 ∈ jumpdests c)

variable {c : Bytes}

private theorem branch (h : header c = true) (value : Nat) :
    Path c ⟨[],value⟩ {} 18 ⟨if value = 0 then 8 else 5,[],[]⟩ := by
  simp only [header,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨a,b,⟨d,f⟩,j,_⟩,dest⟩ := h
  refine Path.first (g := 2) (b := ⟨1,[value],[]⟩) ?_ (by simp) ?_
  · change step c ⟨[],value⟩ ⟨0,[],[]⟩ = _
    simp only [step,a]
  refine Path.first (g := 3) (b := ⟨2,[flag (value = 0)],[]⟩) ?_ (by simp) ?_
  · simp only [step,b]
  refine Path.first (g := 3) (b := ⟨4,[8,flag (value = 0)],[]⟩)
    (Steps.push1 d f) (by simp) ?_
  refine Path.first (g := 10) ?_ (by simp) (.refl _)
  have hj := Steps.conditional (i := ⟨[],value⟩) (x := flag (value = 0))
    (s := []) (mem := []) j dest
  by_cases z : value = 0 <;> simp [flag,z] at hj ⊢ <;> exact hj

theorem entry (h : header c = true) : Path c ⟨[],0⟩ {} 19 ⟨9,[],[]⟩ := by
  have pre := branch h 0
  simp only [header,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨_,_,_,_,_,_,_,dest,_⟩,_⟩ := h
  refine pre.trans (extra := 1) ?_
  change Path c ⟨[],0⟩ ⟨8,[],[]⟩ 1 ⟨9,[],[]⟩
  refine Path.first (g := 1) ?_ (by decide) (.refl _)
  simp only [step,dest]

theorem deny (h : header c = true) {value : Nat} (nz : value ≠ 0)
    (e : Storage.Env) (s : Storage.State) (gas : Nat) :
    Storage.run c ⟨[],value⟩ e gas s = if gas < 22 then (.exception,s)
      else (.done true [] (gas-22),s) := by
  have pre := branch h value
  rw [ite_eq_right nz] at pre
  simp only [header,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨_,_,_,_,a,b,d,_⟩,_⟩ := h
  have endPath : Path c ⟨[],value⟩ ⟨5,[],[]⟩ 4 ⟨7,[0,0],[]⟩ := by
    refine Path.first (g := 2) (b := ⟨6,[0],[]⟩) ?_ (by decide) ?_
    · simp only [step,a]
    refine Path.first (g := 2) ?_ (by decide) (.refl _)
    simp only [step,b]
  exact Storage.stop (Storage.Path.ofPure (pre.trans endPath))
    (Storage.step_halt (by simp only [step,d]; rfl)) gas

end FormalEVM.Proof.Inventory.Boot
