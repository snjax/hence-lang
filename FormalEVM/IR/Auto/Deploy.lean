import FormalEVM.IR.Auto.Linear
import FormalEVM.IR.Auto.Steps
import FormalEVM.IR.Auto.Genesis.Deploy

namespace FormalEVM.IR.Auto
open EVM Proof.Inventory.Boot

def slot (l : Layout) (x : String) :=
  match l.lookup x with
  | some (.direct k) | some (.low k _) => k
  | _ => 0

structure Verified (raw : List Nat) (d : DSL.Contract) (l : Layout) (xs : Genesis)
    (init rt : Bytes) : Prop where
  source : DSL.Source.Translation raw ⟨d,[]⟩
  creation : ∀ sender addr value gas access,
    Deployment.run init sender addr value gas access =
      Genesis.receipt xs (slot l) init rt sender addr value gas access
  initializes : ∀ sender addr access, sender < 2^160 →
    let s := Genesis.apply (slot l) xs sender (Deployment.initial addr access)
    d.initializes sender [] {result := .success 0} (state l s) ∧ Good d l s
  runtime : Runtime d l rt
  inBounds : ∀ x ∈ xs.targets, slot l x ∈ occupied l
  fields : ∀ x ∈ xs.endowed, Genesis.Endow.base x.1 ∈ (banks l).map Prod.snd ∧
    Genesis.Endow.base x.1 + 2^160 ≤ modulus

theorem Verified.installed {raw d l xs init rt} (v : Verified raw d l xs init rt)
    {sender addr value gas access c s paid} (caller : sender < 2^160)
    (ok : Deployment.run init sender addr value gas access = .created c s paid) :
    value = 0 ∧ c = rt ∧ d.initializes sender [] {result := .success 0} (state l s) ∧
    Good d l s ∧ Runtime d l c := by
  rw [v.creation] at ok
  dsimp only [Genesis.receipt,Deployment.install,Deployment.reject] at ok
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
