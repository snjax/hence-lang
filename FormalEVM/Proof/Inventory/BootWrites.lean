import FormalEVM.Proof.Inventory.BootState
import FormalEVM.Proof.Inventory.BootLiteral

/- Iterated code regions. The fresh-store bound removes the EIP-2200 stipend
   threshold from the composite path while retaining all low-gas failures. -/
namespace FormalEVM.Proof.Inventory.Boot
open EVM IR.Region

def storePC (pc k v : Nat) := advance (advance pc v) k

def lastPC (slot : String → Nat) : Assignments → Nat → Nat
  | [], pc => pc
  | (x,v)::xs, pc => if v = 0 then lastPC slot xs pc
    else lastPC slot xs (storePC pc (slot x) v + 1)

def writeFee (s : Storage.State) (k : Nat) := if s.warm k then 20000 else 22100

def charges (slot : String → Nat) : Assignments → Storage.State → Nat
  | [], _ => 0
  | (x,v)::xs, s =>
    if v = 0 then charges slot xs s else
    pushFee v + pushFee (slot x) + writeFee s (slot x) +
      charges slot xs (s.store {} (slot x) v)

def writes (slot : String → Nat) (c : Bytes) : Assignments → Nat → Bool
  | [], _ => true
  | (x,v)::xs, pc =>
    if v = 0 then writes slot c xs pc else
    let p := storePC pc (slot x) v
    literal c pc v && literal c (advance pc v) (slot x) &&
      sees c p [.op 0x55] && writes slot c xs (p+1)

variable {c : Bytes} {pc k v : Nat} {s : Storage.State} {i : Input}

private theorem record (sender addr : Nat) (op : (c[pc]?.getD 0).toNat = 0x55)
    (z : s.current k = 0) (nz : v ≠ 0) :
    Storage.Plain c i {caller := sender, self := addr} ⟨pc,[k,v],[]⟩ s
      (writeFee s k) ⟨pc+1,[],[]⟩ (s.store {} k v) := by
  have h := store (i := i) (mem := []) (xs := []) (s := s) (e := {caller := sender, self := addr})
    (k := k) (v := v) op rfl (by decide)
  have eq : price s {caller := sender, self := addr} k v = writeFee s k := by
    simp [price, Storage.sstoreCost,z,nz,writeFee]
    split <;> rfl
  rw [eq,Nat.max_eq_right (by unfold writeFee; split <;> decide)] at h
  exact h

theorem pathWrites {slot : String → Nat} {xs : Assignments}
    (sender addr : Nat) (fresh : Fresh slot xs s) (h : writes slot c xs pc = true) :
    Storage.Plain c i {caller := sender, self := addr} ⟨pc,[],[]⟩ s (charges slot xs s)
      ⟨lastPC slot xs pc,[],[]⟩ (applyAll slot xs s) := by
  induction xs generalizing s pc with
  | nil => exact .refl _ _
  | cons p xs ih =>
    obtain ⟨x,v⟩ := p
    by_cases z : v = 0
    · simp only [writes, charges, lastPC, applyAll, z,ite_true] at h ⊢
      exact ih fresh.tail h
    simp only [writes,charges,lastPC,applyAll,ite_eq_right z,Bool.and_eq_true] at h ⊢
    obtain ⟨⟨⟨a,b⟩,op⟩,tail⟩ := h
    simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at op
    have pre := (push (i := i) (xs := []) a (by decide)).trans (push b (by simp))
    exact Storage.join (Storage.join (Storage.Path.ofPure pre)
      (record sender addr op.1 (fresh.clear (x,v) (by simp)) z)) (ih fresh.stored tail)

end FormalEVM.Proof.Inventory.Boot
