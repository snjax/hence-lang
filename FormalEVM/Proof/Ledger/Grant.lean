import FormalEVM.Proof.Inventory.BootWrites
import FormalEVM.LP.Layout

/- One initial value generates both writes. The owner key is computed at
   creation time. Zero-valued grants need no stores or warm-key changes. -/
namespace FormalEVM.Proof.Ledger
open EVM IR.Region Inventory.Boot
set_option maxHeartbeats 800000

def seeded (s : Storage.State) (sender n : Nat) :=
  if n = 0 then s else (s.store {} 1 n).store {} (LP.units sender) n

def grantFee (s : Storage.State) (sender n : Nat) :=
  if n = 0 then 0 else
    pushFee n + 6 + writeFee s 1 + 8 + writeFee (s.store {} 1 n) (LP.units sender)

def endPC (pc n : Nat) := if n = 0 then pc else advance pc n + 9

def grant (c : Bytes) (pc n : Nat) :=
  if n = 0 then true else literal c pc n && sees c (advance pc n)
    [.op 0x80,.lit 1 1,.op 0x55,.op 0x33,.lit 1 2,.op 0x01,.op 0x55]

variable {c : Bytes} {pc n k sender addr : Nat} {s : Storage.State} {i : Input}

private theorem record (sender addr : Nat) {xs : List Nat} (lim : xs.length ≤ 1024)
    (op : (c[pc]?.getD 0).toNat = 0x55) (z : s.current k = 0) (nz : n ≠ 0) :
    Storage.Plain c i {caller := sender, self := addr} ⟨pc,k::n::xs,[]⟩ s
      (writeFee s k) ⟨pc+1,xs,[]⟩ (s.store {} k n) := by
  have h := store (i := i) (mem := []) (s := s) (e := {caller := sender, self := addr})
    (k := k) (v := n) op rfl lim
  have eq : price s {caller := sender, self := addr} k n = writeFee s k := by
    simp [price,Storage.sstoreCost,z,nz,writeFee]
    split <;> rfl
  rw [eq,Nat.max_eq_right (by unfold writeFee; split <;> decide)] at h
  exact h

theorem applyGrant (h : grant c pc n = true)
    (who : sender < 2^160) (fresh : ∀ k, s.current k = 0) :
    Storage.Plain c i {caller := sender, self := addr} ⟨pc,[],[]⟩ s
      (grantFee s sender n) ⟨endPC pc n,[],[]⟩ (seeded s sender n) := by
  by_cases z : n = 0
  · simp only [grantFee,endPC,seeded,z,ite_true]
    exact .refl _ _
  simp only [grantFee,endPC,seeded,grant,ite_eq_right z,Bool.and_eq_true] at h ⊢
  obtain ⟨literalH,rest⟩ := h
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at rest
  obtain ⟨dup,⟨slot,one⟩,total,caller,⟨base,two⟩,add,member,_⟩ := rest
  let p := advance pc n
  have pre : Path c i ⟨p,[n],[]⟩ 6 ⟨p+3,[1,n,n],[]⟩ := by
    refine Path.first (g := 3) (b := ⟨p+1,[n,n],[]⟩) ?_ (by simp) ?_
    · simp only [p,step,dup]; rfl
    exact Path.cons (Steps.push1 slot one) (by simp) (.refl _)
  let e : Storage.Env := {caller := sender, self := addr}
  let t := s.store {} 1 n
  have key : Storage.Plain c i e ⟨p+4,[n],[]⟩ t 8 ⟨p+8,[LP.units sender,n],[]⟩ t := by
    refine Storage.first (g := 2) (b := ⟨p+5,[sender,n],[]⟩) (t := t) ?_ (by simp) ?_
    · simp only [p,Storage.step,EVM.step,caller]; rfl
    refine Storage.first (g := 3) (b := ⟨p+7,[2,sender,n],[]⟩) (t := t)
      (Storage.step_next (Steps.push1 base two)) (by simp) ?_
    refine Storage.first (g := 3) (b := ⟨p+8,[LP.units sender,n],[]⟩) (t := t)
      (Storage.step_next ?_) (by simp) (.refl _ _)
    simp only [p,step,add,LP.unitKey who]
  have empty : t.current (LP.units sender) = 0 := by
    rw [Storage.State.store_other _ _ (by unfold LP.units; omega)]
    apply fresh
  have start := (push (i := i) (xs := []) literalH (by simp)).trans pre
  exact Storage.join (Storage.join (Storage.join (Storage.Path.ofPure start)
    (record sender addr (by simp) total (fresh _) z)) key)
      (record sender addr (by simp) member empty z)

end FormalEVM.Proof.Ledger
