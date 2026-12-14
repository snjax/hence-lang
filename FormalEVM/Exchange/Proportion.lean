import FormalEVM.Exchange.Price
import FormalEVM.Exchange.ProportionBlocks

namespace FormalEVM.Exchange.Proportion
open EVM IR.Region Price
set_option maxHeartbeats 1800000

/-- The dynamic return destination is checked separately, at each call site. -/
def check (c : Bytes) (pc reject : Nat) : Bool :=
  decide (pc ∈ jumpdests c ∧ reject ∈ jumpdests c) &&
  sees c pc products &&
  sees c (pc+20) tests &&
  sees c (pc+36) [.lit (size reject) reject,.op 0x57,.op 0x56]

def fee (reject : Nat) : Option (Nat × Nat) → Nat
  | none => 118 + (pushFee reject + 10)
  | some _ => 118 + (pushFee reject + 10) + 8

def landing (reject ret : Nat) (m : Bytes) (tail : List Nat) (x y n d bonus : Nat) :
    Option (Nat × Nat) → Frame
  | none => ⟨reject,ret::values x y n d bonus tail,m⟩
  | some (u,v) => ⟨ret,u::v::tail,m⟩

variable {c : Bytes} {pc dest reject ret : Nat} {i : Input} {m : Bytes}

private theorem push {xs : List Nat}
    (op : (c[pc]?.getD 0).toNat = 95+size dest)
    (val : read (size dest) (c.drop (pc+1)) = dest) :
    step c i ⟨pc,xs,m⟩ = .next (pushFee dest) ⟨pc+1+size dest,dest::xs,m⟩ := by
  by_cases zero : dest = 0
  · subst dest
    simp only [step,op]
    rfl
  by_cases near : dest < 256
  · simp only [size,pushFee,zero,near,↓reduceIte] at *
    exact Proof.Steps.push1 op val
  · simp only [size,pushFee,zero,near,↓reduceIte] at *
    exact push2 op val

private theorem test {xs : List Nat} {cond : Nat} (room : xs.length + 2 ≤ 1024)
    (op : (c[pc]?.getD 0).toNat = 95+size dest)
    (val : read (size dest) (c.drop (pc+1)) = dest)
    (branch : (c[pc+1+size dest]?.getD 0).toNat = 0x57)
    (valid : dest ∈ jumpdests c) :
    Path c i ⟨pc,cond::xs,m⟩ (pushFee dest+10)
      ⟨if cond = 0 then pc+1+size dest+1 else dest,xs,m⟩ := by
  refine Path.cons (push op val) (by simp [pushFee]; split <;> omega) ?_
  exact Path.cons (Proof.Steps.conditional branch valid) (by simp; omega) (.refl _)

/-- A single shared subroutine, including both jumps. Every word is arbitrary.
    On success the two quotients replace the six arguments and the rest of the
    stack and memory are preserved. On rejection the caller may revert directly. -/
theorem run (checked : check c pc reject = true) (target : ret ∈ jumpdests c)
    (i : Input) (m : Bytes) (tail : List Nat) (room : tail.length + 11 ≤ 1024)
    (x y n d bonus : Nat) (_wx : x < modulus) (_wy : y < modulus)
    (_wn : n < modulus) (_wd : d < modulus) (inc : bonus < modulus) :
    Path c i ⟨pc,x::y::n::d::bonus::ret::tail,m⟩ (fee reject (spec x y n d bonus))
      (landing reject ret m tail x y n d bonus (spec x y n d bonus)) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,sees] at checked
  obtain ⟨⟨⟨⟨_,valid⟩,front⟩,back⟩,⟨op,val⟩,branch,jump,_⟩ := checked
  have p := (prefixPath (i:=i) (m:=m) room x y n d bonus ret front back).trans
    (test (by simp [values]; omega) op val branch valid)
  rw [correct inc (good x y n d bonus)]
  by_cases ok : bad x y n d bonus = 0
  · rw [ite_eq_left ok] at p ⊢
    refine p.trans (Path.first (g := 8) ?_ (by simp [landing]; omega) (.refl _))
    simp only [step,jump,ite_eq_left target]
    rfl
  · rw [ite_eq_right ok] at p ⊢
    exact p

end FormalEVM.Exchange.Proportion
