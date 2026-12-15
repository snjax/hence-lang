import FormalEVM.IR.Auto.Fused

namespace FormalEVM.IR.Auto.Compact
open EVM Region StaticABI

/-- A nonzero rejection flag must move the selector outside the ABI table.
    Multiplication by the zero flag works for every nonzero tag. If all
    tags are odd or all have the high bit set one shift suffices. -/
inductive Rule where
  | zero | odd | high

namespace Rule

def accepts : Rule → Nat → Bool
  | .zero, tag => decide (tag ≠ 0)
  | .odd, tag => tag % 2 == 1
  | .high, tag => decide (2^31 ≤ tag)

def check (r : Rule) (c : Bytes) (pc : Nat) :=
  sees c pc (match r with
    | .zero => [.op 0x15, .op 0x02]
    | .odd => [.op 0x1b]
    | .high => [.op 0x1c])

def cost : Rule → Nat
  | .zero => 8
  | _ => 3

def width : Rule → Nat
  | .zero => 2
  | _ => 1

def result : Rule → Nat → Nat → Nat
  | .zero, x, n => if n = 0 then x else 0
  | .odd, x, n => if n < 256 then (x <<< n) % modulus else 0
  | .high, x, n => x >>> n

theorem pass (r : Rule) {i : Input} {n : Nat} (ok : n = 0) :
    r.result (sig i) n = sig i := by
  have small : sig i < modulus := Nat.lt_trans (show sig i < 2^32 from read_lt 4 _) (by decide)
  subst n
  cases r <;> simp [result,Nat.mod_eq_of_lt small]

theorem miss {r : Rule} {i : Input} {n t : Nat} (no : n ≠ 0)
    (tag : r.accepts t = true) : t ≠ r.result (sig i) n := by
  cases r
  · simpa [result,accepts,no] using tag
  · simp only [result]
    simp [accepts] at tag
    split
    · cases n with
      | zero => contradiction
      | succ k =>
        intro same
        rw [same,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ modulus),Nat.shiftLeft_eq,
          Nat.pow_succ,← Nat.mul_assoc,Nat.mul_mod_left] at tag
        contradiction
    · omega
  · have small : sig i < 2^32 := read_lt 4 _
    simp only [result,Nat.shiftRight_eq_div_pow]
    simp [accepts] at tag
    have le : 2^1 ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.div_le_div_left (a := sig i) le (by decide)
    omega

private theorem path {r : Rule} {pc : Nat} {c : Bytes} {i : Input} {xs : List Nat}
    (n : Nat) (h : r.check c pc = true) (room : xs.length ≤ 1021) :
    Path c i ⟨pc,n::sig i::xs,[]⟩ r.cost ⟨pc+r.width,r.result (sig i) n::xs,[]⟩ := by
  cases r <;> simp only [check,sees,Bool.and_eq_true,decide_eq_true_eq, cost,width,result] at h ⊢
  · refine Path.first (g := 3) (b := ⟨pc+1,flag (n = 0)::sig i::xs,[]⟩) ?_
      (by simp; omega) ?_
    · simp only [step,h.1]
    refine Path.first (g := 5) ?_ (by simp; omega) (.refl _)
    have small : sig i < modulus := Nat.lt_trans (show sig i < 2^32 from read_lt 4 _) (by decide)
    by_cases z : n = 0 <;> simp [step,h.2.1,flag,z,Nat.mod_eq_of_lt small]
  · refine Path.first (g := 3) ?_ (by simp; omega) (.refl _)
    simp only [step,h.1]
  · refine Path.first (g := 3) ?_ (by simp; omega) (.refl _)
    simp only [step,h.1]

end Rule

def maskEntry (c : Bytes) (rule : Rule := .zero) :=
  sees c 0 [.op 0x5f,.op 0x35,.lit 1 224,.op 0x1c,.op 0x34] && rule.check c 6

private theorem raw {c : Bytes} {i : Input} {r : Rule} (h : maskEntry c r = true) :
    Path c i {} 13 ⟨6,[i.value,sig i],[]⟩ := by
  simp only [maskEntry,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨a,b,⟨d,v⟩,f,g,_⟩,_⟩ := h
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
  exact .refl _

theorem masked {c : Bytes} {i : Input} {r : Rule} (h : maskEntry c r = true) :
    Path c i {} (13+r.cost) ⟨6+r.width,[r.result (sig i) i.value],[]⟩ :=
  (raw h).trans (Rule.path _ (Bool.and_eq_true_iff.mp h).2 (by simp))

/-- Fold the common size threshold into the rejection flag. -/
def uniformAt (c : Bytes) (pc n : Nat) (rule : Rule := .zero) :=
  sees c pc [.op 0x5f,.op 0x35,.lit 1 224,.op 0x1c,.lit 1 n,.op 0x36,.op 0x10,.op 0x34,
    .op 0x17] && rule.check c (pc+11)

def guardWord (n : Nat) (i : Input) := i.value ||| flag (i.data.length < n)

theorem guard_zero {i : Input} {n : Nat} : guardWord n i = 0 ↔ allowed n i := by
  simp only [guardWord,Nat.or_eq_zero_iff,Proof.flag_zero,Nat.not_lt,allowed]

private theorem uniformRaw {pc n : Nat} {c : Bytes} {i : Input} {xs : List Nat} {r : Rule}
    (h : uniformAt c pc n r = true) (room : xs.length ≤ 1021) :
    Path c i ⟨pc,xs,[]⟩ 24 ⟨pc+11,guardWord n i::sig i::xs,[]⟩ := by
  simp only [uniformAt,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨p,q,⟨r,t⟩,u,⟨a,v⟩,b,d,e,f,_⟩,_⟩ := h
  refine Path.first (g := 2) (b := ⟨pc+1,0::xs,[]⟩) ?_ (by simp; omega) ?_
  · simp only [step,p]
  refine Path.first (g := 3) (b := ⟨pc+2,read 32 i.data::xs,[]⟩) ?_ (by simp; omega) ?_
  · simp only [step,q]; rfl
  refine Path.first (Proof.Steps.push1 r t) (by simp; omega) ?_
  refine Path.first (g := 3) (b := ⟨pc+5,sig i::xs,[]⟩) ?_ (by simp; omega) ?_
  · unfold sig
    rw [← selector]
    simp only [step,u]
  refine Path.first (Proof.Steps.push1 a v) (by simp; omega) ?_
  refine Path.first (g := 2) (b := ⟨pc+8,i.data.length::n::sig i::xs,[]⟩) ?_ (by simp; omega) ?_
  · simp only [step,b]
  let short := flag (i.data.length < n)
  refine Path.first (g := 3) (b := ⟨pc+9,short::sig i::xs,[]⟩) ?_ (by simp; omega) ?_
  · simp only [step,d,short]
  refine Path.first (g := 2) (b := ⟨pc+10,i.value::short::sig i::xs,[]⟩) ?_ (by simp; omega) ?_
  · simp only [step,e]
  refine Path.first (g := 3) (b := ⟨pc+11,(i.value ||| short)::sig i::xs,[]⟩) ?_ (by simp; omega) ?_
  · simp only [step,f]
  exact .refl _

theorem uniformOn {pc n : Nat} {c : Bytes} {i : Input} {xs : List Nat} {r : Rule}
    (h : uniformAt c pc n r = true) (room : xs.length ≤ 1021) :
    Path c i ⟨pc,xs,[]⟩ (24+r.cost) ⟨pc+11+r.width,r.result (sig i) (guardWord n i)::xs,[]⟩ :=
  (uniformRaw h room).trans (Rule.path _ (Bool.and_eq_true_iff.mp h).2 room)

def uniformEntry (c : Bytes) (n : Nat) (r : Rule := .zero) := uniformAt c 0 n r

theorem uniformMask {n : Nat} {c : Bytes} {i : Input} {r : Rule} (h : uniformEntry c n r = true) :
    Path c i {} (24+r.cost) ⟨11+r.width,[r.result (sig i) (guardWord n i)],[]⟩ :=
  uniformOn (xs := []) h (by simp)

end FormalEVM.IR.Auto.Compact
