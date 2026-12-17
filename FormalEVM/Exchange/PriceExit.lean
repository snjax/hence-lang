import FormalEVM.Exchange.Push
import FormalEVM.Exchange.PriceKernel

/-! Static guard, DIV and jump proofs shared across coefficient changes. -/
namespace FormalEVM.Exchange.Price
open EVM DSL.Exchange IR.Region
set_option maxHeartbeats 900000

def result : Exact → Nat → Nat → Nat
  | .input, a, b => a/b
  | .output, a, b => (1+a/b) % modulus

def divideFee : Exact → Nat | .input => 5 | .output => 11
def divideBytes : Exact → Nat | .input => 1 | .output => 4
def divideOps : Exact → List Insn
  | .input => [.op 4]
  | .output => [.op 4,.lit 1 1,.op 1]

namespace Tail
variable {c : Bytes} {i : Input} {m : Bytes} {pc dest reject reply : Nat} {e : Exact}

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

theorem test (q : Operands)
    (h : sees c pc [.lit (size dest) dest,.op 0x57] = true)
    (valid : dest ∈ jumpdests c) :
    Path.Below 6 c i ⟨pc,[q.bad,q.a,q.b],m⟩ (pushFee dest+10)
      ⟨if q.bad = 0 then pc+1+size dest+1 else dest,[q.a,q.b],m⟩ := by
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨a,v⟩,b,_⟩ := h
  refine Path.Below.cons (push a v) (by simp [pushFee]; split <;> decide) ?_
  exact Path.Below.cons (Proof.Steps.conditional b valid) (by simp) (.refl _)

theorem jump (x : Nat)
    (h : sees c pc [.lit (size dest) dest,.op 0x56] = true)
    (valid : dest ∈ jumpdests c) :
    Path.Below 6 c i ⟨pc,[x],m⟩ (pushFee dest+8) ⟨dest,[x],m⟩ := by
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨a,v⟩,b,_⟩ := h
  refine Path.Below.cons (push a v) (by simp [pushFee]; split <;> decide) ?_
  refine Path.Below.first (g := 8) ?_ (by simp) (.refl _)
  simp only [step,b,ite_eq_left valid]

theorem divide (a b : Nat) (h : sees c pc (divideOps e) = true) :
    Path.Below 6 c i ⟨pc,[a,b],m⟩ (divideFee e) ⟨pc+divideBytes e,[result e a b],m⟩ := by
  cases e <;> simp only [divideOps,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  · refine Path.Below.first (g := 5) ?_ (by simp [divideFee]) (.refl _)
    simp only [step,h.1]; rfl
  · obtain ⟨d,⟨a',v⟩,j,_⟩ := h
    refine Path.Below.first (g := 5) (b := ⟨pc+1,[a/b],m⟩) ?_ (by simp [divideFee]) ?_
    · simp only [step,d]
    refine Path.Below.first (Proof.Steps.push1 a' v) (by simp [divideFee]) ?_
    refine Path.Below.first (g := 3) ?_ (by simp [divideFee]) (.refl _)
    simp only [step,j]; rfl

end Tail
end FormalEVM.Exchange.Price
