import FormalEVM.IR.BucketGate

/-! Five transient-gate bytes precede the same selector instructions.
    Table entries are absolute PCs. No relocation of a JUMPDEST is
    inferred from slicing the code. -/
namespace FormalEVM.IR.GatedBucket
open EVM Region Bucket
set_option maxHeartbeats 700000

variable {c : Bytes} {i : Input} {mode : Mode}

def table (c : Bytes) := read 32 (c.drop 11)

def header (c : Bytes) := sees c 5 [.op 0x5f,.op 0x35,.lit 1 224,.op 0x1c]

private theorem extract (h : header c = true) : Path c i ⟨5,[],[]⟩ 11 ⟨10,[sig i],[]⟩ := by
  simp only [header,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨a,b,⟨d,v⟩,f,_⟩ := h
  refine Path.first (g := 2) (b := ⟨6,[0],[]⟩) ?_ (by simp) ?_
  · simp only [step,a]
  refine Path.first (g := 3) (b := ⟨7,[read 32 i.data],[]⟩) ?_ (by simp) ?_
  · simp only [step,b]; rfl
  refine Path.first (g := 3) (b := ⟨9,[224,read 32 i.data],[]⟩)
    (Proof.Steps.push1 d v) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨10,[sig i],[]⟩) ?_ (by simp) (.refl _)
  unfold sig
  rw [← selector]
  simp only [step,f]

/-- The three layouts occupy the same 47 bytes. A table byte names a
    four-byte aligned branch, leaving room for up to 1024 bytes of routing. -/
def indexOps (c : Bytes) : Mode → Bool
  | .high => sees c 43 [.op 0x81, .lit 1 27, .op 0x1c]
  | .low => sees c 43 [.op 0x81, .lit 1 31, .op 0x16]
  | .divisor d => decide (0 < d ∧ d ≤ 32) && sees c 43 [.lit 1 d, .op 0x82, .op 0x06]

def head (c : Bytes) (mode : Mode) :=
  header c && decide ((c[10]?.getD 0).toNat = 0x7f) && indexOps c mode &&
  sees c 47 [.op 0x1a, .lit 1 2, .op 0x1b, .op 0x56]

def entry (c : Bytes) (idx : Nat) := (byteAt idx (table c) <<< 2) % modulus

theorem bound (i : Input) (ok : head c mode = true) : mode.index (sig i) < 32 := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  cases mode with
  | high => exact Indexed.bound i
  | low => exact Nat.lt_succ_of_le Nat.and_le_left
  | divisor d =>
    simp only [indexOps,Bool.and_eq_true,decide_eq_true_eq] at h
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ h.1.1) h.1.2

private theorem prepare (a : header c = true) (b : (c[10]?.getD 0).toNat = 0x7f) :
    Path c i ⟨5,[],[]⟩ 14 ⟨43,[table c,sig i],[]⟩ := by
  refine Path.trans (extra := 3) (extract a) ?_
  refine Path.first (g := 3) (b := ⟨43,[table c,sig i],[]⟩) ?_ (by simp) (.refl _)
  unfold step; dsimp only; rw [b]; rfl

private theorem pick (op : indexOps c mode = true) :
    Path c i ⟨43,[table c,sig i],[]⟩ (mode.cost-31)
      ⟨47,[mode.index (sig i),table c,sig i],[]⟩ := by
  cases mode with
  | high =>
    simp only [indexOps,sees,Bool.and_eq_true,decide_eq_true_eq] at op
    obtain ⟨a,⟨b,v⟩,j,_⟩ := op
    refine Path.first (g := 3) (b := ⟨44,[sig i,table c,sig i],[]⟩) ?_ (by simp [Mode.cost]) ?_
    · unfold step; dsimp only; rw [a]; rfl
    refine Path.first (Proof.Steps.push1 b v) (by simp [Mode.cost]) ?_
    refine Path.first (g := 3) (b := ⟨47,[sig i >>> 27,table c,sig i],[]⟩) ?_
      (by simp [Mode.cost]) (.refl _)
    unfold step; dsimp only; rw [j]; rfl
  | low =>
    simp only [indexOps,sees,Bool.and_eq_true,decide_eq_true_eq] at op
    obtain ⟨a,⟨b,v⟩,j,_⟩ := op
    refine Path.first (g := 3) (b := ⟨44,[sig i,table c,sig i],[]⟩) ?_ (by simp [Mode.cost]) ?_
    · unfold step; dsimp only; rw [a]; rfl
    refine Path.first (Proof.Steps.push1 b v) (by simp [Mode.cost]) ?_
    refine Path.first (g := 3) (b := ⟨47,[31 &&& sig i,table c,sig i],[]⟩) ?_
      (by simp [Mode.cost]) (.refl _)
    unfold step; dsimp only; rw [j]; rfl
  | divisor d =>
    simp only [indexOps,sees,Bool.and_eq_true,decide_eq_true_eq] at op
    obtain ⟨⟨pos,_⟩,⟨b,v⟩,a,j,_⟩ := op
    refine Path.first (Proof.Steps.push1 b v) (by simp [Mode.cost]) ?_
    refine Path.first (g := 3) (b := ⟨46,[sig i,d,table c,sig i],[]⟩) ?_ (by simp [Mode.cost]) ?_
    · unfold step; dsimp only; rw [a]; rfl
    refine Path.first (g := 5) (b := ⟨47,[sig i % d,table c,sig i],[]⟩) ?_
      (by simp [Mode.cost]) (.refl _)
    simp only [step,j,ite_eq_right (Nat.ne_of_gt pos)]

private theorem land {x : Nat} (op : sees c 47 [.op 0x1a,.lit 1 2,.op 0x1b,.op 0x56] = true)
    (ok : entry c x ∈ jumpdests c) :
    Path c i ⟨47,[x,table c,sig i],[]⟩ 17 ⟨entry c x,[sig i],[]⟩ := by
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at op
  obtain ⟨a,⟨b,v⟩,d,j,_⟩ := op
  refine Path.first (g := 3) (b := ⟨48,[byteAt x (table c),sig i],[]⟩) ?_ (by simp) ?_
  · unfold step; dsimp only; rw [a]; rfl
  refine Path.first (Proof.Steps.push1 b v) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨51,[entry c x,sig i],[]⟩) ?_ (by simp) ?_
  · unfold step; dsimp only; rw [d]; rfl
  refine Path.first (g := 8) (b := ⟨entry c x,[sig i],[]⟩) ?_ (by simp) (.refl _)
  simp only [step,j,ite_eq_left ok]

theorem arrive (op : head c mode = true)
    (ok : entry c (mode.index (sig i)) ∈ jumpdests c) :
    Path c i ⟨5,[],[]⟩ mode.cost ⟨entry c (mode.index (sig i)),[sig i],[]⟩ := by
  simp only [head,Bool.and_eq_true,decide_eq_true_eq] at op
  obtain ⟨⟨⟨a,b⟩,d⟩,j⟩ := op
  have h := ((prepare (i := i) a b).trans (pick d)).trans (land j ok)
  have eq : 14 + (mode.cost - 31) + 17 = mode.cost := by cases mode <;> rfl
  exact eq ▸ h

end FormalEVM.IR.GatedBucket
