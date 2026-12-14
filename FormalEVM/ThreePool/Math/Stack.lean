import FormalEVM.IR.Dispatch
namespace FormalEVM.ThreePool.Math
open EVM IR.Region
set_option maxHeartbeats 1500000

def size (dest : Nat) := if dest = 0 then 0 else if dest < 256 then 1 else 2
def pushFee (dest : Nat) := if dest = 0 then 2 else 3
variable {c : Bytes} {pc dest reject ret : Nat} {i : Input} {m : Bytes}
theorem push {xs : List Nat}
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

theorem test {xs : List Nat} {cond : Nat} (room : xs.length + 2 ≤ 1024)
    (op : (c[pc]?.getD 0).toNat = 95+size dest)
    (val : read (size dest) (c.drop (pc+1)) = dest)
    (branch : (c[pc+1+size dest]?.getD 0).toNat = 0x57)
    (valid : dest ∈ jumpdests c) :
    Path c i ⟨pc,cond::xs,m⟩ (pushFee dest+10)
      ⟨if cond = 0 then pc+1+size dest+1 else dest,xs,m⟩ := by
  refine Path.cons (push op val) (by simp [pushFee]; split <;> omega) ?_
  exact Path.cons (Proof.Steps.conditional branch valid) (by simp; omega) (.refl _)


theorem jump {xs : List Nat} (room : xs.length ≤ 1024)
    (op : (c[pc]?.getD 0).toNat = 0x56) (valid : dest ∈ jumpdests c) :
    Path c i ⟨pc,dest::xs,m⟩ 8 ⟨dest,xs,m⟩ := by
  refine Path.first (g:=8) ?_ (by simp; assumption) (.refl _)
  simp only [step,op,ite_eq_left valid]

private theorem dupCore {xs : List Nat} {k x : Nat}
    (op : (c[pc]?.getD 0).toNat = k+128) (limit : k < 16)
    (atK : xs[k]? = some x) :
    step c i ⟨pc,xs,m⟩ = .next 3 ⟨pc+1,x::xs,m⟩ := by
  simp only [step,op]
  have small : width (k+128) = 0 := by unfold width; split <;> omega
  split <;> try omega
  rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel, atK]

private theorem swapCore {xs : List Nat} {k x y : Nat}
    (op : (c[pc]?.getD 0).toNat = k+143) (limit : 1 ≤ k ∧ k ≤ 16)
    (atK : (x::xs)[k]? = some y) :
    step c i ⟨pc,x::xs,m⟩ = .next 3 ⟨pc+1,(y::xs).set k x,m⟩ := by
  simp only [step,op]
  have small : width (k+143) = 0 := by unfold width; split <;> omega
  split <;> try omega
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
    Nat.add_sub_cancel,atK]
  rfl

theorem duplicate {xs tail : List Nat} {k : Nat}
    (op : (c[pc]?.getD 0).toNat = k-1+128) (limit : k ≤ 16)
    (lt : k-1 < xs.length) :
    step c i ⟨pc,xs++tail,m⟩ = .next 3 ⟨pc+1,(xs[k-1]?.getD 0::xs)++tail,m⟩ := by
  apply dupCore op (by omega)
  rw [List.getElem?_append_left lt, List.getElem?_eq_getElem lt]
  rfl

theorem permute {xs tail : List Nat} {k x : Nat}
    (op : (c[pc]?.getD 0).toNat = k+143) (limit : 1 ≤ k ∧ k ≤ 16)
    (lt : k < (x::xs).length) :
    step c i ⟨pc,(x::xs)++tail,m⟩ =
      .next 3 ⟨pc+1,((x::xs)[k]?.getD 0::xs).set k x ++ tail,m⟩ := by
  rw [←List.set_append_left _ _ (by simpa using lt)]
  apply swapCore op limit
  change ((x::xs)++tail)[k]? = _
  rw [List.getElem?_append_left lt, List.getElem?_eq_getElem lt]
  rfl
end FormalEVM.ThreePool.Math
