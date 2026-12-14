import FormalEVM.IR.Auto.Linear
import FormalEVM.IR.Auto.Steps
import FormalEVM.Proof.Inventory.BootFlexible

namespace FormalEVM.IR.Auto
open EVM Proof.Inventory.Boot

def slot (l : Layout) (x : String) :=
  match l.lookup x with
  | some (.direct k) => k
  | _ => 0

/-- Only the assignment list is consumed by the shared deployment checker. -/
def stores (xs : Assignments) : DSL.Inventory.Scheme := ⟨"",[],xs,[]⟩

structure Verified (raw : List Nat) (d : DSL.Contract) (l : Layout) (xs : Assignments)
    (init rt : Bytes) : Prop where
  source : DSL.Source.Translation raw ⟨d,[]⟩
  creation : ∀ sender addr value gas access,
    Deployment.run init sender addr value gas access =
      Flexible.receipt (stores xs) (slot l) init rt addr value gas access
  initializes : ∀ sender addr access, sender < 2^160 →
    let s := applyAll (slot l) xs (Deployment.initial addr access)
    d.initializes sender [] {result := .success 0} (state l s) ∧ Good d l s
  runtime : Runtime d l rt
  inBounds : ∀ p ∈ xs, slot l p.1 ∈ occupied l

theorem deploy {l : Layout} {xs : Assignments} {init rt : Bytes}
    (h : Flexible.checked (stores xs) (slot l) init rt = true)
    (keys : (xs.map (fun p => slot l p.1)).Nodup) (sender addr value gas access) :
    Deployment.run init sender addr value gas access =
      Flexible.receipt (stores xs) (slot l) init rt addr value gas access :=
  Flexible.runFresh h _ _ _ _ _ ⟨keys, fun _ _ => rfl⟩

theorem Verified.installed {raw d l xs init rt} (v : Verified raw d l xs init rt)
    {sender addr value gas access c s paid} (caller : sender < 2^160)
    (ok : Deployment.run init sender addr value gas access = .created c s paid) :
    value = 0 ∧ c = rt ∧ d.initializes sender [] {result := .success 0} (state l s) ∧
    Good d l s ∧ Runtime d l c := by
  rw [v.creation] at ok
  dsimp only [Flexible.receipt,Deployment.install,Deployment.reject] at ok
  split at ok
  · next z =>
    split at ok
    · contradiction
    split at ok
    · contradiction
    cases ok
    have h := v.initializes sender addr access caller
    exact ⟨z,rfl,h.1,h.2,v.runtime⟩
  · split at ok <;> first | contradiction | split at ok <;> contradiction

end FormalEVM.IR.Auto
