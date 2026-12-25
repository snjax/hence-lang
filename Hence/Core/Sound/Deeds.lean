import Hence.Core.Sound.Spares

/-! What each deed of a history does to storage, in plain words: a call of one of our contracts, a creation by others,
and a creation by our own code. All of it follows from what `Explained` says about the deed. -/
namespace Hence.Core
open EVM (Bytes Hash)
open World.Calls World.Execution Storage Sound

variable {P : Package} [H : Hash] {asked : List Bytes}

/-- Whenever others can see a state, a slot has a value only where an entry with a value lies. -/
theorem Package.At.held {x : Sound.Account} {φ : Phase} {s : Spec.State} (h : P.At asked x φ) (is : φ.state? = some s)
    {k : Nat} (some_ : x.storage k ≠ 0) : ∃ T ks, P.Lies asked T ks k ∧ s T ks ≠ 0 := by
  have rep := h.exact is
  by_cases out : P.layout.Outside asked k
  · exact absurd (rep.rest k out) some_
  obtain ⟨c,h⟩ := Classical.not_forall.mp out
  obtain ⟨valid,h⟩ := Classical.not_imp.mp h
  obtain ⟨known,h⟩ := Classical.not_imp.mp h
  obtain rfl := Classical.not_not.mp h
  rw [rep.read valid known] at some_
  unfold Package.cells at some_
  split at some_
  · next T p found =>
    have here := List.find?_some found
    simp only [decide_eq_true_eq] at here
    refine ⟨T,c.keys,⟨p,List.mem_of_find?_eq_some found,?_⟩,fun zero => some_ (by rw [zero]; exact Piece.of_zero _)⟩
    obtain ⟨entry,keys,field⟩ := c
    obtain ⟨rfl,rfl⟩ := here
    exact ⟨valid,known,rfl⟩
  · exact absurd rfl some_

/-- The world `j` became `k` when the contract `me` was created in the state `s`. -/
structure Package.Founds (P : Package) [Hash] (asked : List Bytes) (me : World.Address) (s : Spec.State) (j k : State) : Prop where
  /-- Every other account keeps its storage, the creator too. -/
  others : ∀ a, a ≠ me → Untouched j k a
  /-- Nothing is in the transient storage of the new contract. -/
  transient : k.ledger.state.transient me = fun _ => 0
  /-- A slot of the new contract has a value only where an entry with a value lies. -/
  storage : ∀ x, k.ledger.state.current me x ≠ 0 → ∃ T ks, P.Lies asked T ks x ∧ s T ks ≠ 0

omit H in
theorem Package.At.founds [Hash] {me : World.Address} {s : Spec.State} {j k : State} (h : P.At asked (account me k) (.idle s))
    (others : ∀ a, a ≠ me → Untouched j k a) : P.Founds asked me s j k := by
  refine ⟨others,funext fun x => ?_,fun x some_ => h.held rfl some_⟩
  by_cases lock : P.guard = some x
  · have zero := h.phase.1
    unfold Package.lock at zero
    rw [lock] at zero
    exact zero
  · exact h.quiet x lock

namespace Open

/-- What a deed does to storage. -/
def Deed.Spares [Hash] (asked : List Bytes) : Deed → Prop
  | .visit v => v.Spares asked
  -- a failed creation has no world of its own, see `founded`
  | .birth C o b => ∀ j, b = some (.created j) → ∃ r : Spec.Outcome,
      (Abi.create C.package.spec (ctx (o.entry (C.package.initcode C.init o)) (o.frame (C.package.initcode C.init o))) o.data).Permits
        [] (.success r) ∧ C.package.Founds asked o.me r.state o.world j
  | .child C data value v =>
      (v.reply (.create "" [] [] 0) = .failed → ∀ a, Untouched v.parent.journal v.after a) ∧
      (v.reply (.create "" [] [] 0) ≠ .failed → ∃ r : Spec.Outcome,
        (Abi.create C.package.spec (v.birth value) data).Permits [] (.success r) ∧
        C.package.Founds asked v.fresh r.state v.parent.journal v.after)

theorem Deed.Meets.spares {d : Deed} (h : d.Meets asked) : d.Spares asked := by
  match d, h with
  | .visit v, h => exact Visit.Meets.spares h
  | .birth C o b, ⟨_,made,begins,_⟩ =>
    intro j e
    cases made.symm.trans e
    cases begins with
    | done _ r flow _ ready apart => exact ⟨r,flow,ready.founds apart⟩
  | .child C data value v, ⟨raised,apart⟩ =>
    refine ⟨fun failed a => apart a fun no => absurd failed no,fun made => ?_⟩
    have others := fun a ne => apart a fun _ => ne
    revert raised made
    generalize v.reply (.create "" [] [] 0) = answer
    intro raised made
    cases raised with
    | barred | short | failed => exact absurd rfl made
    | done r flow ready => exact ⟨r,flow,ready.founds others⟩

end Open
end Hence.Core
