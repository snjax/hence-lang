import FormalEVM.IR.Indexed

namespace FormalEVM.IR.Bucket
open EVM Region
set_option maxHeartbeats 700000

inductive Mode
  | high
  | low
  | divisor (n : Nat)
  deriving Repr

def Mode.index : Mode → Nat → Nat
  | .high, s => s >>> 27
  | .low, s => 31 &&& s
  | .divisor d, s => s % d

def Mode.cost : Mode → Nat
  | .divisor _ => 42
  | _ => 40

/-- The three layouts occupy the same 47 bytes. A table byte names a
    four-byte aligned branch, leaving room for up to 1024 bytes of routing. -/
def Mode.check (c : Bytes) : Mode → Bool
  | .high => sees c 38 [.op 0x81, .lit 1 27, .op 0x1c]
  | .low => sees c 38 [.op 0x81, .lit 1 31, .op 0x16]
  | .divisor d => decide (0 < d ∧ d ≤ 32) && sees c 38 [.lit 1 d, .op 0x82, .op 0x06]

def head (c : Bytes) (mode : Mode) :=
  header c && decide ((c[5]?.getD 0).toNat = 0x7f) && mode.check c &&
  sees c 42 [.op 0x1a, .lit 1 2, .op 0x1b, .op 0x56]

def entry (c : Bytes) (idx : Nat) := (byteAt idx (Indexed.table c) <<< 2) % modulus

variable {c : Bytes} {i : Input} {mode : Mode}

theorem bound (i : Input) (ok : head c mode = true) : mode.index (sig i) < 32 := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  cases mode with
  | high => exact Indexed.bound i
  | low => exact Nat.lt_succ_of_le Nat.and_le_left
  | divisor d =>
    simp only [Mode.check,Bool.and_eq_true,decide_eq_true_eq] at h
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ h.1.1) h.1.2

private theorem prepare (a : header c = true) (b : (c[5]?.getD 0).toNat = 0x7f) :
    Path c i {} 14 ⟨38,[Indexed.table c,sig i],[]⟩ := by
  refine Path.trans (extra := 3) (extract a) ?_
  refine Path.first (g := 3) (b := ⟨38,[Indexed.table c,sig i],[]⟩) ?_ (by simp) (.refl _)
  unfold step; dsimp only; rw [b]; rfl

private theorem pick (op : mode.check c = true) :
    Path c i ⟨38,[Indexed.table c,sig i],[]⟩ (mode.cost-31)
      ⟨42,[mode.index (sig i),Indexed.table c,sig i],[]⟩ := by
  cases mode with
  | high =>
    simp only [Mode.check,sees,Bool.and_eq_true,decide_eq_true_eq] at op
    obtain ⟨a,⟨b,v⟩,j,_⟩ := op
    refine Path.first (g := 3) (b := ⟨39,[sig i,Indexed.table c,sig i],[]⟩) ?_ (by simp [Mode.cost]) ?_
    · unfold step; dsimp only; rw [a]; rfl
    refine Path.first (Proof.Steps.push1 b v) (by simp [Mode.cost]) ?_
    refine Path.first (g := 3) (b := ⟨42,[sig i >>> 27,Indexed.table c,sig i],[]⟩) ?_
      (by simp [Mode.cost]) (.refl _)
    unfold step; dsimp only; rw [j]; rfl
  | low =>
    simp only [Mode.check,sees,Bool.and_eq_true,decide_eq_true_eq] at op
    obtain ⟨a,⟨b,v⟩,j,_⟩ := op
    refine Path.first (g := 3) (b := ⟨39,[sig i,Indexed.table c,sig i],[]⟩) ?_ (by simp [Mode.cost]) ?_
    · unfold step; dsimp only; rw [a]; rfl
    refine Path.first (Proof.Steps.push1 b v) (by simp [Mode.cost]) ?_
    refine Path.first (g := 3) (b := ⟨42,[31 &&& sig i,Indexed.table c,sig i],[]⟩) ?_
      (by simp [Mode.cost]) (.refl _)
    unfold step; dsimp only; rw [j]; rfl
  | divisor d =>
    simp only [Mode.check,sees,Bool.and_eq_true,decide_eq_true_eq] at op
    obtain ⟨⟨pos,_⟩,⟨b,v⟩,a,j,_⟩ := op
    refine Path.first (Proof.Steps.push1 b v) (by simp [Mode.cost]) ?_
    refine Path.first (g := 3) (b := ⟨41,[sig i,d,Indexed.table c,sig i],[]⟩) ?_ (by simp [Mode.cost]) ?_
    · unfold step; dsimp only; rw [a]; rfl
    refine Path.first (g := 5) (b := ⟨42,[sig i % d,Indexed.table c,sig i],[]⟩) ?_
      (by simp [Mode.cost]) (.refl _)
    simp only [step,j,ite_eq_right (Nat.ne_of_gt pos)]

private theorem land {x : Nat} (op : sees c 42 [.op 0x1a,.lit 1 2,.op 0x1b,.op 0x56] = true)
    (ok : entry c x ∈ jumpdests c) :
    Path c i ⟨42,[x,Indexed.table c,sig i],[]⟩ 17 ⟨entry c x,[sig i],[]⟩ := by
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at op
  obtain ⟨a,⟨b,v⟩,d,j,_⟩ := op
  refine Path.first (g := 3) (b := ⟨43,[byteAt x (Indexed.table c),sig i],[]⟩) ?_ (by simp) ?_
  · unfold step; dsimp only; rw [a]; rfl
  refine Path.first (Proof.Steps.push1 b v) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨46,[entry c x,sig i],[]⟩) ?_ (by simp) ?_
  · unfold step; dsimp only; rw [d]; rfl
  refine Path.first (g := 8) (b := ⟨entry c x,[sig i],[]⟩) ?_ (by simp) (.refl _)
  simp only [step,j,ite_eq_left ok]

theorem arrive (op : head c mode = true)
    (ok : entry c (mode.index (sig i)) ∈ jumpdests c) :
    Path c i {} mode.cost ⟨entry c (mode.index (sig i)),[sig i],[]⟩ := by
  simp only [head,Bool.and_eq_true,decide_eq_true_eq] at op
  obtain ⟨⟨⟨a,b⟩,d⟩,j⟩ := op
  have h := ((prepare (i := i) a b).trans (pick d)).trans (land j ok)
  have eq : 14 + (mode.cost - 31) + 17 = mode.cost := by cases mode <;> rfl
  exact eq ▸ h

end FormalEVM.IR.Bucket
