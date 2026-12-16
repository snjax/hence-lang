import FormalEVM.Proof.Inventory.BootFlexible
import FormalEVM.IR.Auto.Genesis.Endow

namespace FormalEVM.IR.Auto
open EVM Proof.Inventory.Boot

/-- Physical writes in order of execution. The initialization proof
    relates this schedule to the simultaneous equations in the DSL. -/
structure Genesis where
  callers : List String
  fixed : Assignments
  endowed : Genesis.Endow.Entries := []

namespace Genesis
open Region

def targets (g : Genesis) := g.callers ++ g.fixed.map Prod.fst

def stamp (slot : String → Nat) (sender : Nat) : List String → Storage.State → Storage.State
  | [], s => s
  | x::xs, s => stamp slot sender xs (s.store {} (slot x) sender)

def scalars (slot : String → Nat) (g : Genesis) (sender : Nat) (s : Storage.State) :=
  applyAll slot g.fixed (stamp slot sender g.callers s)

def apply (slot : String → Nat) (g : Genesis) (sender : Nat) (s : Storage.State) :=
  Endow.apply sender g.endowed (scalars slot g sender s)

def fee (slot : String → Nat) (sender : Nat) : List String → Storage.State → Nat
  | [], _ => 0
  | x::xs, s =>
    2 + pushFee (slot x) + price s {} (slot x) sender +
      fee slot sender xs (s.store {} (slot x) sender)

def after (slot : String → Nat) : List String → Nat → Nat
  | [], pc => pc
  | x::xs, pc => after slot xs (advance (pc+1) (slot x) + 1)

def installs (slot : String → Nat) (c : Bytes) : List String → Nat → Bool
  | [], _ => true
  | x::xs, pc =>
    sees c pc [.op 0x33] && literal c (pc+1) (slot x) &&
    sees c (advance (pc+1) (slot x)) [.op 0x55] &&
    installs slot c xs (advance (pc+1) (slot x) + 1)

variable {slot : String → Nat} {sender pc : Nat} {xs : List String} {s : Storage.State}
  {c : Bytes} {i : Input} {g : Genesis}

theorem freshStamp {fixed : Assignments}
    (h : Fresh slot (xs.map (fun x => (x,sender)) ++ fixed) s) :
    Fresh slot fixed (stamp slot sender xs s) ∧ (stamp slot sender xs s).refund = s.refund := by
  induction xs generalizing s with
  | nil => exact ⟨h,rfl⟩
  | cons x xs ih =>
    simp only [List.map_cons, List.cons_append] at h
    obtain ⟨rest,back⟩ := ih h.stored
    have z : s.current (slot x) = 0 := h.clear (x,sender) (by simp)
    refine ⟨rest,?_⟩
    rw [stamp,back]
    by_cases zero : sender = 0 <;> simp [Storage.State.store,Storage.refundDelta,z,zero]

theorem fresh (sender : Nat) (keys : (g.targets.map slot).Nodup)
    (empty : ∀ k, s.current k = 0) :
    Fresh slot g.fixed (stamp slot sender g.callers s) ∧
    (scalars slot g sender s).refund = s.refund := by
  have a : Fresh slot (g.callers.map (fun x => (x,sender)) ++ g.fixed) s := by
    refine ⟨?_,fun _ _ => empty _⟩
    simpa [targets,List.map_map,Function.comp_def] using keys
  obtain ⟨h,r⟩ := freshStamp a
  exact ⟨h,(refund h).trans r⟩

theorem untouched {key : Nat} (outside : ∀ x ∈ g.targets, key ≠ slot x)
    (other : ∀ x ∈ g.endowed, key ≠ Endow.key sender x.1) :
    (apply slot g sender s).current key = s.current key := by
  simp only [targets,List.forall_mem_append,List.forall_mem_map] at outside
  rw [apply,Endow.untouched other,scalars,Proof.Inventory.Boot.untouched outside.2]
  have h := outside.1
  generalize g.callers = names at h ⊢
  induction names generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    rw [stamp, ih h.2, Storage.State.store_other _ _ h.1]

/-- A zero creator still touches the slot. The stipend guard can exceed
    the price of such a write even when the slot was initially cold. -/
theorem path (sender addr : Nat) (ok : installs slot c xs pc = true) :
    ∃ need, Storage.Path c i {caller := sender, self := addr} ⟨pc,[],[]⟩ s
      (fee slot sender xs s) need ⟨after slot xs pc,[],[]⟩ (stamp slot sender xs s) ∧
      need ≤ fee slot sender xs s + 2301 := by
  induction xs generalizing s pc with
  | nil => exact ⟨0,.refl _ _,Nat.zero_le _⟩
  | cons x xs ih =>
    simp only [installs, Bool.and_eq_true] at ok
    obtain ⟨⟨⟨a,b⟩,d⟩,tail⟩ := ok
    simp only [sees, Bool.and_eq_true,decide_eq_true_eq] at a d
    have caller : Storage.Plain c i {caller := sender, self := addr}
        ⟨pc,[],[]⟩ s 2 ⟨pc+1,[sender],[]⟩ s := by
      apply Storage.one
      · simp only [Storage.step, EVM.step,a.1]
        rfl
      · simp
    have pushKey := push (i := i) (xs := [sender]) b (by simp)
    have before := Storage.join caller (Storage.Path.ofPure pushKey)
    have put := store (s := s) (i := i) (e := {caller := sender,self := addr})
      (xs := []) (mem := []) (k := slot x) (v := sender) d.1 rfl (by decide)
    change Storage.Path _ _ _ _ _ (price s {} (slot x) sender)
      (max 2301 (price s {} (slot x) sender)) _ (s.store {} (slot x) sender) at put
    obtain ⟨_,rest,lim⟩ := ih (s := s.store {} (slot x) sender) tail
    refine ⟨_, (before.trans put).trans rest, ?_⟩
    simp only [fee]
    omega

end Genesis
end FormalEVM.IR.Auto
