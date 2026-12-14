import FormalEVM.IR.Region

/- Minimal big-endian PUSHn from a checked code region, including PUSH0.
   A single path lemma handles fixed and relocatable constants alike. -/
namespace FormalEVM.Proof.Inventory.Boot
open EVM IR.Region

def size (n : Nat) := if n = 0 then 0 else n.log2/8 + 1

def pushFee (n : Nat) := if n = 0 then 2 else 3

def advance (pc n : Nat) := pc + 1 + size n

def literal (c : Bytes) (pc n : Nat) :=
  decide (size n ≤ 32) && sees c pc [.lit (size n) n]

variable {c : Bytes} {pc n : Nat} {i : Input} {m : Bytes}

set_option maxHeartbeats 2500000 in
private theorem positive {w : Nat} (op : (c[pc]?.getD 0).toNat = 95+w)
    (arg : read w (c.drop (pc+1)) = n) (lo : 0 < w) (hi : w ≤ 32) (xs : List Nat) :
    step c i ⟨pc,xs,m⟩ = .next 3 ⟨pc+1+w,n::xs,m⟩ := by
  have hw : width (95+w) = w := by unfold width; split <;> omega
  simp only [step,op]
  split <;> first | omega | simp only [hw,ite_eq_left lo,arg]

theorem pushMemory (h : literal c pc n = true) {xs : List Nat} (lim : xs.length < 1024) :
    Path c i ⟨pc,xs,m⟩ (pushFee n) ⟨advance pc n,n::xs,m⟩ := by
  simp only [literal,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hi,⟨op,arg⟩,_⟩ := h
  by_cases z : n = 0
  · subst n
    change (c[pc]?.getD 0).toNat = 95 at op
    refine Path.cons (g := 2) ?_ (by simp; omega) (.refl _)
    simp only [step,op]
    rfl
  · have lo : 0 < size n := by simp [size,z]
    rw [pushFee,ite_eq_right z]
    exact Path.cons (positive op arg lo hi xs) (by simp; omega) (.refl _)

theorem push (h : literal c pc n = true) {xs : List Nat} (lim : xs.length < 1024) :
    Path c i ⟨pc,xs,[]⟩ (pushFee n) ⟨advance pc n,n::xs,[]⟩ :=
  pushMemory h lim

end FormalEVM.Proof.Inventory.Boot
