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

namespace FormalEVM.IR.Auto.Compact
open EVM Region StaticABI

/-- Fold the common size threshold into the mask instead of guarding
    every handler separately. The zero tag must be absent from the table. -/
def uniformAt (c : Bytes) (pc n : Nat) :=
  sees c pc [.op 0x5f,.op 0x35,.lit 1 224,.op 0x1c,.lit 1 n,.op 0x36,.op 0x10,.op 0x34,
    .op 0x17,.op 0x15,.op 0x02]

theorem uniformOn {pc n : Nat} {c : Bytes} {i : Input} {xs : List Nat}
    (h : uniformAt c pc n = true) (room : xs.length ≤ 1021) :
    Path c i ⟨pc,xs,[]⟩ 32 ⟨pc+13,(if allowed n i then sig i else 0)::xs,[]⟩ := by
  simp only [uniformAt,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨p,q,⟨r,t⟩,u,⟨a,v⟩,b,d,e,f,g,j,_⟩ := h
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
  refine Path.first (g := 3) (b := ⟨pc+12,flag (allowed n i)::sig i::xs,[]⟩) ?_ (by simp; omega) ?_
  · simp only [step,g,short,Nat.or_eq_zero_iff,Proof.flag_zero,Nat.not_lt,allowed]
  refine Path.first (g := 5) ?_ (by simp; omega) (.refl _)
  have small : sig i < modulus := Nat.lt_trans (show sig i < 2^32 from read_lt 4 _) (by decide)
  by_cases ok : allowed n i <;> simp [step,j,flag,ok,Nat.mod_eq_of_lt small]

def uniformEntry (c : Bytes) (n : Nat) := uniformAt c 0 n

theorem uniformMask {n : Nat} {c : Bytes} {i : Input} (h : uniformEntry c n = true) :
    Path c i {} 32 ⟨13,[if allowed n i then sig i else 0],[]⟩ :=
  uniformOn (xs := []) h (by simp)

end FormalEVM.IR.Auto.Compact
