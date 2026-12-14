import FormalEVM.IR.Dispatch

namespace FormalEVM.IR.Indexed
open EVM Region
set_option maxHeartbeats 350000
set_option maxRecDepth 8000

def slot (s : Nat) := s >>> 27

def table (c : Bytes) := read 32 (c.drop 6)

def entry (c : Bytes) (idx : Nat) := (byteAt idx (table c) <<< 1) % modulus

/-- A table of 32 two-byte-aligned destinations packed into PUSH32.
    A lookup alone never authorizes a call. Every live bucket must then
    check the full signature and any other ABI constraints. -/
def check (c : Bytes) :=
  header c && decide ((c[5]?.getD 0).toNat = 0x7f) &&
  sees c 38 [.op 0x81, .lit 1 27, .op 0x1c, .op 0x1a, .lit 1 1, .op 0x1b, .op 0x56]

theorem bound (i : Input) : slot (sig i) < 32 := by
  have h : sig i < 2^32 := read_lt 4 _
  rw [slot,Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (by decide)]
  exact h

variable {c : Bytes} {i : Input}

private theorem shift (op : (c[45]?.getD 0).toNat = 0x1b) (v s : Nat) :
    step c i ⟨45,[1,v,s],[]⟩ = .next 3 ⟨46,[(v <<< 1)%modulus,s],[]⟩ := by
  unfold step; dsimp only; rw [op]; rfl

private theorem branch {dst x : Nat} (op : (c[46]?.getD 0).toNat = 0x56) (good : dst ∈ jumpdests c) :
    step c i ⟨46,[dst,x],[]⟩ = .next 8 ⟨dst,[x],[]⟩ := by
  simp only [step,op,ite_eq_left good]

theorem route (op : check c = true)
    (safe : ∀ idx : Fin 32, entry c idx ∈ jumpdests c) :
    Path c i {} 40 ⟨entry c (slot (sig i)),[sig i],[]⟩ := by
  simp only [check,sees,Bool.and_eq_true,decide_eq_true_eq] at op
  obtain ⟨⟨h,a⟩,b,⟨d,v⟩,f,g,⟨k,u⟩,l,j,_⟩ := op
  refine Path.trans (extra := 29) (extract h) ?_
  refine Path.first (g := 3) (b := ⟨38,[table c,sig i],[]⟩) ?_ (by simp) ?_
  · unfold step; dsimp only; rw [a]; rfl
  refine Path.first (g := 3) (b := ⟨39,[sig i,table c,sig i],[]⟩) ?_ (by simp) ?_
  · unfold step; dsimp only; rw [b]; rfl
  refine Path.first (Proof.Steps.push1 d v) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨42,[slot (sig i),table c,sig i],[]⟩) ?_ (by simp) ?_
  · unfold step; dsimp only; rw [f]; rfl
  refine Path.first (g := 3) (b := ⟨43,[byteAt (slot (sig i)) (table c),sig i],[]⟩) ?_ (by simp) ?_
  · unfold step; dsimp only; rw [g]; rfl
  refine Path.first (Proof.Steps.push1 k u) (by simp) ?_
  refine Path.first (shift l (byteAt (slot (sig i)) (table c)) (sig i)) (by simp) ?_
  have good : entry c (slot (sig i)) ∈ jumpdests c := safe ⟨_,bound i⟩
  exact .cons (branch j good) (by simp) (.refl _)

end FormalEVM.IR.Indexed
