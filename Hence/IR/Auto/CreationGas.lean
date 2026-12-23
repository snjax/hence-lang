import Hence.IR.Auto.Deploy
import Hence.Proof.Fees

/- A Cancun deployment bound for checked, argument-free Auto constructors.
   Charge each emitted store as a fresh cold write. An arbitrary access list
   can only reduce that component, but must still be paid for in full. -/
namespace Hence.IR.Auto
open EVM Proof.Inventory.Boot

namespace Genesis

def callerCap (slot : String → Nat) : List String → Nat
  | [] => 0
  | x::xs => 2 + pushFee (slot x) + 22100 + callerCap slot xs

def fixedCap (slot : String → Nat) : Assignments → Nat
  | [] => 0
  | (x,v)::xs => if v = 0 then fixedCap slot xs else
    pushFee v + pushFee (slot x) + 22100 + fixedCap slot xs

def endowedCap : Endow.Entries → Nat
  | [] => 0
  | (_,v)::xs => pushFee v + 14 + 22100 + endowedCap xs

def cap (g : Genesis) (slot : String → Nat) (init rt : Bytes) : Nat :=
  Deployment.base init +
    ((if Flexible.legacy init then 19 else 15) + callerCap slot g.callers +
      fixedCap slot g.fixed + endowedCap g.endowed + returnFee rt.length) +
    Deployment.deposit rt

private theorem callersBound (slot : String → Nat) (sender : Nat) (xs : List String)
    (s : Storage.State) : fee slot sender xs s ≤ callerCap slot xs := by
  induction xs generalizing s with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [fee, callerCap]
    exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _)
      (Storage.writeBound s {} (slot x) sender)) (ih _)

private theorem fixedBound (slot : String → Nat) (xs : Assignments) (s : Storage.State) :
    charges slot xs s ≤ fixedCap slot xs := by
  induction xs generalizing s with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    obtain ⟨x,v⟩ := x
    rw [charges, fixedCap]
    split
    · exact ih s
    · have h : writeFee s (slot x) ≤ 22100 := by unfold writeFee; split <;> decide
      exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) h) (ih _)

private theorem endowedBound (sender : Nat) (xs : Endow.Entries) (s : Storage.State) :
    Endow.fee sender xs s ≤ endowedCap xs := by
  induction xs generalizing s with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    obtain ⟨tag,v⟩ := x
    rw [Endow.fee, endowedCap]
    exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _)
      (Storage.writeBound s {} (Endow.key sender tag) v)) (ih _)

theorem upper (g : Genesis) (slot : String → Nat) (init rt : Bytes)
    (sender : Nat) (s : Storage.State) :
    Deployment.base init + cost g slot init rt sender s + Deployment.deposit rt ≤
      cap g slot init rt := by
  have c := callersBound slot sender g.callers s
  have f := fixedBound slot g.fixed (stamp slot sender g.callers s)
  have e := endowedBound sender g.endowed (scalars slot g sender s)
  unfold cost cap
  omega

end Genesis

/-- The bound includes transaction intrinsic gas and runtime code deposit.
    The envelope and fresh address have the same assumptions as Deployment.run. -/
def CreationGas (init rt : Bytes) (cap : Nat) : Prop :=
  ∀ sender addr gas access, cap + Deployment.accessFee access ≤ gas →
    ∃ s paid, paid ≤ cap + Deployment.accessFee access ∧
      Deployment.run init sender addr 0 gas access = .created rt s paid

theorem Genesis.creationGas {init rt xs cap} {loc : String → Nat}
    (install : ∀ sender addr value gas access,
      Deployment.run init sender addr value gas access =
        Genesis.receipt xs loc init rt sender addr value gas access)
    (h : Genesis.cap xs loc init rt = cap) : CreationGas init rt cap := by
  intro sender addr gas access enough
  have bound := Genesis.upper xs loc init rt sender (Deployment.initial addr access)
  rw [h] at bound
  rw [install, Genesis.receipt]
  rw [ite_eq_left rfl, Deployment.install]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  refine ⟨_,_,?_,rfl⟩
  omega

theorem Verified.creationGas {raw d l xs init rt cap} (v : Verified raw d l xs init rt)
    (h : Genesis.cap xs (slot l) init rt = cap) : CreationGas init rt cap :=
  Genesis.creationGas v.creation h

end Hence.IR.Auto
