import Hence.Core.Sound.Calls
import Hence.Core.Exec.Text

/-! The storage changes only where the specification changes its state.

`Package.At` says of every slot what is in it: the slot of an entry holds the entry, and every other slot holds what was
there before the contract, so in a new account nothing. A write that the specification does not know would break this at
the end of the call. Here this is said once more about two moments, in the words of the specification. -/
namespace Hence.Core
open EVM (Bytes Hash)
open World.Calls Storage

/-- The state that others can see in this phase. There is none while a call leaves no method open. -/
def Phase.state? : Phase → Option Spec.State
  | .idle s => some s
  | .busy w => w.map (·.state)

/-- The entry `T[ks]`, or a part of it, lies in the slot `x`. -/
def Package.Lies (P : Package) [Hash] (asked : List Bytes) (T : String) (ks : List Nat) (x : Nat) : Prop :=
  ∃ p, (T,p) ∈ P.places ∧ P.layout.Valid ⟨p.entry,ks,p.field⟩ ∧ P.layout.Asked asked ⟨p.entry,ks,p.field⟩ ∧
    P.layout.slot ⟨p.entry,ks,p.field⟩ = x

/-- The storage changes only where the specification changes its state. Between two moments of a history, let the state
    be `s` at the first one and `t` at the second one. If a slot has another value now, an entry lies there that is
    different in `s` and `t`. -/
def Package.Confined (P : Package) : Prop :=
  ∀ [Hash] {asked : List Bytes} {left : Nat → Nat} {x y : Sound.Account} {φ ψ : Phase} {s t : Spec.State},
    P.At asked x φ left → P.At asked y ψ left → φ.state? = some s → ψ.state? = some t →
    ∀ k, y.storage k ≠ x.storage k → ∃ T ks, P.Lies asked T ks k ∧ s T ks ≠ t T ks

variable {P : Package} [H : Hash] {asked : List Bytes} {left : Nat → Nat} {x : Sound.Account} {φ : Phase} {s : Spec.State}

/-- Whenever others can see a state, the storage is exactly this state. -/
theorem Package.At.exact (h : P.At asked x φ left) (is : φ.state? = some s) :
    Represents P.layout asked x.storage (P.cells s) left := by
  match φ, h.phase with
  | .idle _, h => cases is; exact h.2.1
  | .busy none, _ => cases is
  | .busy (some _), h => cases is; exact h.2.2.1

/-- Two storages, two states. A slot differs only where an entry is different, or where no entry lies and there was
    something else before the contract. -/
theorem Package.differs {p q l m : Nat → Nat} {s t : Spec.State} (a : Represents P.layout asked p (P.cells s) l)
    (b : Represents P.layout asked q (P.cells t) m) {k : Nat} (moved : q k ≠ p k) :
    (∃ T ks, P.Lies asked T ks k ∧ s T ks ≠ t T ks) ∨ P.layout.Outside asked k ∧ m k ≠ l k := by
  by_cases out : P.layout.Outside asked k
  · exact .inr ⟨out,by rwa [← b.rest k out,← a.rest k out]⟩
  refine .inl ?_
  obtain ⟨c,h⟩ := Classical.not_forall.mp out
  obtain ⟨valid,h⟩ := Classical.not_imp.mp h
  obtain ⟨known,h⟩ := Classical.not_imp.mp h
  obtain rfl := Classical.not_not.mp h
  rw [a.read valid known,b.read valid known] at moved
  unfold Package.cells at moved
  split at moved
  · next T p found =>
    have here := List.find?_some found
    simp only [decide_eq_true_eq] at here
    refine ⟨T,c.keys,⟨p,List.mem_of_find?_eq_some found,?_⟩,fun same => moved (by rw [same])⟩
    obtain ⟨entry,keys,field⟩ := c
    obtain ⟨rfl,rfl⟩ := here
    exact ⟨valid,known,rfl⟩
  · exact absurd rfl moved

/-- A slot has a value only where an entry with a value lies, or where no entry lies and there was one before the contract. -/
theorem Package.holds {p l : Nat → Nat} {s : Spec.State} (a : Represents P.layout asked p (P.cells s) l) {k : Nat}
    (some_ : p k ≠ 0) : (∃ T ks, P.Lies asked T ks k ∧ s T ks ≠ 0) ∨ P.layout.Outside asked k ∧ l k ≠ 0 := by
  have none_ : P.cells (fun _ _ => 0) = fun _ => 0 := funext fun c => by
    unfold Package.cells
    split
    · exact Piece.of_zero _
    · rfl
  have zero : Represents P.layout asked (fun _ => 0) (P.cells fun _ _ => 0) := by rw [none_]; exact .empty
  exact (P.differs zero a some_).imp (fun ⟨T,ks,lies,other⟩ => ⟨T,ks,lies,Ne.symm other⟩) id

omit H in
theorem Package.confined (P : Package) : P.Confined := by
  intro H asked left x y φ ψ s t a b hs ht k moved
  exact (P.differs (a.exact hs) (b.exact ht) moved).elim id fun h => absurd rfl h.2

end Hence.Core
