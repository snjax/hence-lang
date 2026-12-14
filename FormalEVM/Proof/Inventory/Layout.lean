import FormalEVM.DSL.Inventory.Balance
import FormalEVM.EVM.Storage

namespace FormalEVM.Proof.Inventory
open EVM DSL.Inventory

/-- Physical locations are a proposal. Different declared fields must be disjoint. -/
structure Layout (d : Scheme) (slot : String → Nat) : Prop where
  fits : ∀ x ∈ d.slots, slot x < 256
  separate : ∀ x ∈ d.slots, ∀ y ∈ d.slots, slot x = slot y → x = y

instance (d : Scheme) (slot : String → Nat) : Decidable (Layout d slot) :=
  decidable_of_iff ((∀ x ∈ d.slots, slot x < 256) ∧
    (∀ x ∈ d.slots, ∀ y ∈ d.slots, slot x = slot y → x = y))
    ⟨fun ⟨a,b⟩ => ⟨a,b⟩, fun h => ⟨h.fits,h.separate⟩⟩

def Models (d : Scheme) (slot : String → Nat) (s : Storage.State) (st : DSL.State) :=
  s.Valid ∧ Good d st ∧ ∀ x ∈ d.slots, s.current (slot x) = get st x

end FormalEVM.Proof.Inventory
