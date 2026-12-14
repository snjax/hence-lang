import FormalEVM.IR.CompactEntry

namespace FormalEVM.IR.Region.Compact
open EVM

variable {c : Bytes} {pc reads x paid : Nat} {i : Input}

/-- Skip all one-argument methods on a short call. Long calls can still read. -/
def size (c : Bytes) (pc reads : Nat) :=
  sees c pc [.lit 1 36,.op 0x36,.op 0x10,.lit 1 reads,.op 0x57] &&
    decide (reads ∈ jumpdests c)

theorem choose (h : size c pc reads = true) : Path c i ⟨pc,[x],[]⟩ 21
    ⟨if i.data.length < 36 then reads else pc+7,[x],[]⟩ := by
  simp only [size,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨a,v⟩,b,d,⟨f,u⟩,j,_⟩,valid⟩ := h
  refine Path.first (Proof.Steps.push1 a v) (by simp) ?_
  refine Path.first (g := 2) (b := ⟨pc+3,[i.data.length,36,x],[]⟩) ?_ (by simp) ?_
  · simp only [step,b]
  refine Path.first (g := 3) (b := ⟨pc+4,[flag (i.data.length < 36),x],[]⟩) ?_ (by simp) ?_
  · simp only [step,d]
  refine Path.first (Proof.Steps.push1 f u) (by simp) ?_
  refine Path.first (Proof.Steps.conditional j valid) (by simp) ?_
  by_cases short : i.data.length < 36
  · simp only [flag,short,↓reduceIte,Nat.one_ne_zero]
    exact .refl _
  · simp only [flag,short,↓reduceIte]
    exact .refl _

theorem sized (h : size c pc reads = true) (p : Path c i {} paid ⟨pc,[x],[]⟩) :
    Path c i {} (paid+21) ⟨if i.data.length < 36 then reads else pc+7,[x],[]⟩ :=
  p.trans (choose h)

end FormalEVM.IR.Region.Compact
