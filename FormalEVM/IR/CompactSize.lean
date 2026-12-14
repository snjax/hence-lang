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

/-- A missing fourth byte contributes zero under CALLDATALOAD right padding. -/
theorem fullSelector (h : sig i % 256 ≠ 0) : 4 ≤ i.data.length := by
  apply Nat.le_of_not_gt
  intro bad
  apply h
  change read (3+1) i.data % 256 = 0
  rw [read_split 3 1, List.drop_eq_nil_of_le (by omega)]
  change (read 3 i.data * 256 + 0) % 256 = 0
  simp

private def scan : (Nat × Nat × List Nat) → UInt8 → (Nat × Nat × List Nat) :=
  fun (pc,skip,ds) b =>
    if skip = 0 then (pc+1,width b.toNat,if b = 0x5b then pc::ds else ds)
    else (pc+1,skip-1,ds)

private theorem found {bs : Bytes} {n skip p : Nat} {ds : List Nat}
    (h : p ∈ (bs.foldl scan (n,skip,ds)).2.2) :
    p ∈ ds ∨ ∃ j, p = n+j ∧ bs[j]? = some 0x5b := by
  induction bs generalizing n skip ds with
  | nil => exact .inl h
  | cons a tail ih =>
    have lift {next : Nat} {out : List Nat}
        (t : p ∈ (tail.foldl scan (n+1,next,out)).2.2) :
        p ∈ out ∨ ∃ j, p = n+j ∧ (a::tail)[j]? = some 0x5b := by
      rcases ih t with old | ⟨j,e,v⟩
      · exact .inl old
      · exact .inr ⟨j+1,by omega,by simpa using v⟩
    rw [List.foldl_cons] at h
    by_cases start : skip = 0
    · by_cases isDest : a = 0x5b
      · simp only [scan,start,isDest,↓reduceIte] at h
        rcases lift h with old | good
        · rcases List.mem_cons.mp old with eq | prior
          · exact .inr ⟨0,eq,by simp [isDest]⟩
          · exact .inl prior
        · exact .inr good
      · simp only [scan,start,isDest,↓reduceIte] at h
        exact lift h
    · simp only [scan,start,↓reduceIte] at h
      exact lift h

theorem atJumpdest (h : pc ∈ jumpdests c) :
    Path c i ⟨pc,[x],[]⟩ 1 ⟨pc+1,[x],[]⟩ := by
  have valid : c[pc]? = some 0x5b := by
    rcases found (p := pc) (bs := c) (n := 0) (skip := 0) (ds := []) h with old | ⟨j,e,v⟩
    · simp at old
    · simpa [e] using v
  refine Path.first (g := 1) (b := ⟨pc+1,[x],[]⟩) ?_ (by simp) (.refl _)
  simp only [step,valid]
  rfl

theorem arrive (h : size c pc reads = true) (p : Path c i {} paid ⟨reads,[x],[]⟩) :
    Path c i {} (paid+1) ⟨reads+1,[x],[]⟩ :=
  p.trans (atJumpdest (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2))

end FormalEVM.IR.Region.Compact
