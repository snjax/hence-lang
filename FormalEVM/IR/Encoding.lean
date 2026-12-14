import FormalEVM.IR.Dispatch

/- Short and ordinary inventory bodies share their stack, opcode and
   budget proofs. The encoding determines only the immediate widths.
   A zero-width slot literal must actually decode to zero. -/
namespace FormalEVM.IR.Region
open EVM
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

structure Encoding where
  pushZero : Bool
  near : Bool

namespace Encoding

def standard : Encoding := ⟨false,false⟩

def slot (f : Encoding) (k : Nat) := if f.pushZero && k == 0 then 0 else 1

def fee (f : Encoding) (k : Nat) := if f.slot k = 0 then 2 else 3

def jump (f : Encoding) := if f.near then 1 else 2

variable {c : Bytes} {i : Input} {pc k : Nat} {xs : List Nat}

theorem pushSlot (f : Encoding) (op : (c[pc]?.getD 0).toNat = 95+f.slot k)
    (arg : read (f.slot k) (c.drop (pc+1)) = k) (lim : xs.length < 1024) :
    Path c i ⟨pc,xs,[]⟩ (f.fee k) ⟨pc+1+f.slot k,k::xs,[]⟩ := by
  unfold fee slot at *
  split at op <;> rename_i eq
  · simp only [eq,↓reduceIte] at arg ⊢
    change 0 = k at arg
    subst k
    refine Path.cons (g := 2) ?_ (by simp; omega) (.refl _)
    simp only [step,op]
  · simp only [eq] at arg ⊢
    exact Path.cons (Proof.Steps.push1 op arg) (by simp; omega) (.refl _)

theorem pushJump (f : Encoding) (op : (c[pc]?.getD 0).toNat = 95+f.jump)
    (arg : read f.jump (c.drop (pc+1)) = k) :
    step c i ⟨pc,xs,[]⟩ = .next 3 ⟨pc+1+f.jump,k::xs,[]⟩ := by
  unfold jump at *
  split <;> rename_i eq <;> simp only [eq,↓reduceIte] at op arg
  · exact Proof.Steps.push1 op arg
  · exact push2 op arg

end Encoding

variable {c : Bytes} {i : Input} {pc x : Nat}

theorem sendWithTail {v : Nat} {tail : List Nat} (limit : tail.length ≤ 1022)
    (ok : sees c pc [.op 0x5f,.op 0x52,.lit 1 32,.op 0x5f,.op 0xf3] = true) :
    Path c i ⟨pc,v::tail,[]⟩ 13 ⟨pc+5,0::32::tail,write 32 v⟩ ∧
    step c i ⟨pc+5,0::32::tail,write 32 v⟩ = .halt 0 false (write 32 v) := by
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨a,b,⟨d,f⟩,j,z,_⟩ := ok
  constructor
  · refine Path.first (g := 2) (b := ⟨pc+1,0::v::tail,[]⟩) ?_ (by simp; omega) ?_
    · simp only [step,a]
    refine Path.first (g := 6) (b := ⟨pc+2,tail,write 32 v⟩) ?_ (by simp; omega) ?_
    · simp only [step,b]
      change Action.next 6 ⟨pc+2,tail,put [] 0 (write 32 v)⟩ = _
      have nonempty : write 32 v ≠ [] := by intro h; have len := congrArg List.length h; simp at len
      simp [put,slice,nonempty]
    refine Path.first (Proof.Steps.push1 d f) (by simp; omega) ?_
    refine Path.first (g := 2) ?_ (by simp; omega) (.refl _)
    simp only [step,j]
  · simp only [step,z]
    simp [expand,slice,List.take_of_length_le]
    <;> rfl

theorem sendWord {v : Nat}
    (ok : sees c pc [.op 0x5f,.op 0x52,.lit 1 32,.op 0x5f,.op 0xf3] = true) :
    Path c i ⟨pc,[v,x],[]⟩ 13 ⟨pc+5,[0,32,x],write 32 v⟩ ∧
    step c i ⟨pc+5,[0,32,x],write 32 v⟩ = .halt 0 false (write 32 v) :=
  sendWithTail (by simp) ok

end FormalEVM.IR.Region
