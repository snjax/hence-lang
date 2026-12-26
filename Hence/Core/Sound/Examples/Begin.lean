import Hence.Core.Sound.History

/-! A history may begin in a world in which a contract is there already. These worlds are no beginning: other code at the
address, a value in a slot that no field explains, a lock that is still closed, a state that breaks an invariant, a counter
that will pass its limit, two packages for one address. -/
namespace Hence.Core.Sound.Begin
open Hence.Core.Open
open World.Execution (State)
open EVM (Bytes Hash)

variable [Hash] {cs : List Child} {F : Origins} {before : List Bytes} {w : Chain} {a : World.Address} {C : Child}

theorem code (there : (a,C) ∈ w.ours) (other : ¬ C.package.Image (account a w.state).code) : ¬ Standing cs F before w :=
  fun h => have ⟨_,_,_,_,at_⟩ := h.rests a C there; other at_.code

/-- The states that `F` names have other values for the fields that stand in the code. -/
theorem engraved (there : (a,C) ∈ w.ours) {S : Spec.State → Prop} (from_ : F a C = some S)
    (other : ∀ s, S s → ¬ C.package.Fixed (w.state.ledger.code a) s) : ¬ Standing cs F before w := fun h => by
  obtain ⟨T,s,e,here,at_⟩ := h.rests a C there
  rw [from_] at e; cases e
  exact other s here (at_.fixed s rfl)

theorem hidden (there : (a,C) ∈ w.ours) {k : Nat} (nobody : C.package.layout.Outside before k)
    (some_ : (account a w.state).storage k ≠ 0) : ¬ Standing cs F before w :=
  fun h => have ⟨_,_,_,_,at_⟩ := h.rests a C there; some_ (at_.phase.2.1.rest k nobody)

theorem locked (there : (a,C) ∈ w.ours) (closed : C.package.lock (account a w.state) ≠ 0) : ¬ Standing cs F before w :=
  fun h => have ⟨_,_,_,_,at_⟩ := h.rests a C there; closed at_.phase.1

theorem broken (there : (a,C) ∈ w.ours) {S : Spec.State → Prop} (from_ : F a C = some S)
    (bad : ∀ s, S s → ¬ Spec.Valid C.package.spec s) : ¬ Standing cs F before w := fun h => by
  obtain ⟨T,s,e,here,at_⟩ := h.rests a C there
  rw [from_] at e; cases e
  exact bad s here at_.phase.2.2

/-- The proof of a method can use a limit that no invariant states, for example that a counter stays below 2^64. A state from
which some calls lead beyond it is no beginning, even if the state itself is within the limit. -/
theorem spent {S : Spec.State → Prop} {s t : Spec.State} (from_ : F a C = some S) (here : S s) (on : Onward C.package a s t)
    {l : Spec.Limit} (some_ : l ∈ C.package.limits) (over : ¬ l.Holds t) : ¬ Standing cs F before w :=
  fun h => over (h.limits a C S from_ s here t on l some_)

theorem twice {D : Child} (one : (a,C) ∈ w.ours) (two : (a,D) ∈ w.ours) (other : C ≠ D) : ¬ Standing cs F before w :=
  fun h => other (h.one a C D one two)

/-- `F` can name every state. Then the guarantee does not say where a state comes from, only that it is valid. So whoever
reports about a contract that was there has to show the states that `F` names. -/
theorem vague {P : Package} {s : Spec.State} : Since P a (some fun _ => True) s := ⟨s,trivial,.refl⟩

/-- A contract that was there does not count as created in the history: its state comes from the one it had. -/
theorem kept {S : Spec.State → Prop} {asked : List Bytes} {log : List Deed} {v : Chain} (h : Explained asked log v F)
    (all : Closed asked log fun _ _ => True) (from_ : F a C = some S) (there : (a,C) ∈ v.ours) :
    ∃ s t, S s ∧ Onward C.package a s t ∧ C.package.At asked (account a v.state) (.idle t) := by
  obtain ⟨t,since,at_⟩ := h.now _ all a C there trivial
  rw [from_] at since
  obtain ⟨s,here,on⟩ := since
  exact ⟨s,t,here,on,at_⟩

end Hence.Core.Sound.Begin
