import FormalEVM.IR.Guard
import FormalEVM.Proof.Inventory.BootLiteral

/- An ABI branch can reuse a single body for many source-level aliases.
   Check the actual edge, including its JUMPDEST, LIFO convention and price. -/
namespace FormalEVM.IR.Ledger
open EVM Region Proof.Inventory.Boot

def edge (c : Bytes) (pc dest : Nat) :=
  sees c pc [.lit 2 dest,.op 0x56] && decide (dest ∈ jumpdests c)

def direct (c : Bytes) (pc dest : Nat) :=
  sees c pc [.op 0x50] && edge c (pc+1) dest && sees c dest [.op 0x5b]

def constant (c : Bytes) (pc reply n : Nat) :=
  sees c pc [.op 0x50] && literal c (pc+1) n && edge c (advance (pc+1) n) reply

variable {c : Bytes} {i : Input} {pc dest n x : Nat}

theorem follow (h : edge c pc dest = true) {xs : List Nat} (lim : xs.length ≤ 1023) :
    Path c i ⟨pc,xs,[]⟩ 11 ⟨dest,xs,[]⟩ := by
  simp only [edge,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨op,arg⟩,j,_⟩,dst⟩ := h
  refine Path.first (push2 op arg) (by simp; omega) ?_
  refine Path.cons (g := 8) ?_ (by simp; omega) (.refl _)
  simp only [step,j,ite_eq_left dst]

theorem discard (h : sees c pc [.op 0x50] = true) :
    Path c i ⟨pc,[x],[]⟩ 2 ⟨pc+1,[],[]⟩ := by
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at h
  refine Path.cons (g := 2) ?_ (by simp) (.refl _)
  simp only [step,h.1]

theorem enter (h : sees c pc [.op 0x5b] = true) {xs : List Nat} (lim : xs.length ≤ 1024) :
    Path c i ⟨pc,xs,[]⟩ 1 ⟨pc+1,xs,[]⟩ := by
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at h
  refine Path.cons (g := 1) ?_ (by simpa using lim) (.refl _)
  simp only [step,h.1]

theorem directPath (h : direct c pc dest = true) :
    Path c i ⟨pc,[x],[]⟩ 14 ⟨dest+1,[],[]⟩ := by
  simp only [direct,Bool.and_eq_true] at h
  exact ((discard h.1.1).trans (follow h.1.2 (by simp))).trans (enter h.2 (by simp))

theorem constantPath (h : constant c pc dest n = true) :
    Path c i ⟨pc,[x],[]⟩ (2 + pushFee n + 11) ⟨dest,[n],[]⟩ := by
  simp only [constant,Bool.and_eq_true] at h
  exact ((discard h.1.1).trans (push h.1.2 (by simp))).trans (follow h.2 (by simp))

end FormalEVM.IR.Ledger
