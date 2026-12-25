import Hence.Core.Sound.Upgrades
import Hence.Core.Sound.Deeds

/-! The storage of a contract that has been upgraded, in plain words.

The second version need not have a field for everything that the first one stored. Nobody erases what it drops: it
stays in its slots for ever, with the values that it had at the upgrade. All of this follows from `Succession.At`. -/
namespace Hence.Core
open EVM (Bytes Hash)
open World hiding Bytes
open World.Calls World.Execution Storage Sound

/-- One state, one storage. -/
theorem Storage.Represents.whole [Hash] {L : Layout} {asked : List Bytes} {p q : Nat → Nat} {s : Cell → Nat} {l : Nat → Nat}
    (a : Represents L asked p s l) (b : Represents L asked q s l) : p = q := funext fun x => by
  by_cases out : L.Outside asked x
  · exact (a.rest x out).trans (b.rest x out).symm
  obtain ⟨c,h⟩ := Classical.not_forall.mp out
  obtain ⟨valid,h⟩ := Classical.not_imp.mp h
  obtain ⟨known,h⟩ := Classical.not_imp.mp h
  obtain rfl := Classical.not_not.mp h
  exact (a.read valid known).trans (b.read valid known).symm

/-- A change of one entry leaves the others alone. -/
private theorem update_apart {s : Spec.State} {T T' : String} {ks ks' : List Nat} {d : Spec.Delta} (h : ¬ (T = T' ∧ ks = ks')) :
    s.update [⟨T',ks',d⟩] T ks = s T ks := by
  have none_ : Spec.deltas [⟨T',ks',d⟩] T ks = [] := by
    unfold Spec.deltas
    rw [List.filter_cons_of_neg (by simp only [Bool.and_eq_true,beq_iff_eq]; exact fun ⟨a,b⟩ => h ⟨a.symm,b.symm⟩)]; rfl
  unfold Spec.State.update
  rw [none_]
  simp [Spec.result,Spec.assigned,Spec.debits,Spec.credits]

namespace Succession
variable [Hash] {C : Succession} {asked : List Bytes} {me x : World.Address} {j k : State} {was s t u : Spec.State} {n : Nat}

/-- After the upgrade a slot has a value only where the second version has an entry with a value, or where it has none and
    the first version left one with a value. `Guarantee.confined` gives the premise. -/
theorem held (confined : C.old.Confined ∧ C.new.Confined) (h : C.At asked me j (.second x was s))
    (some_ : j.ledger.state.current me n ≠ 0) :
    (∃ T ks, C.new.Lies asked T ks n ∧ s T ks ≠ 0) ∨
    C.new.layout.Outside asked n ∧ ∃ T ks, C.old.Lies asked T ks n ∧ was T ks ≠ 0 := by
  obtain ⟨_,_,_,_,_,before,old,new⟩ := h
  rcases confined.2.values new rfl n with h | h | ⟨out,same⟩
  · exact .inl h
  · exact absurd h some_
  · exact .inr ⟨out,old.held confined.1 rfl fun zero => some_ (Eq.trans same zero)⟩

/-- Between two moments after the upgrade a slot changes only where an entry of the second version changes. So everything
    that the second version has dropped stays as it was. -/
theorem kept (confined : C.old.Confined ∧ C.new.Confined) (a : C.At asked me j (.second x was s))
    (b : C.At asked me k (.second x was t)) (moved : k.ledger.state.current me n ≠ j.ledger.state.current me n) :
    ∃ T ks, C.new.Lies asked T ks n ∧ s T ks ≠ t T ks := by
  obtain ⟨_,_,_,_,_,before,old,a⟩ := a
  obtain ⟨_,_,_,_,_,before',old',b⟩ := b
  rw [← (old.exact rfl).whole (old'.exact rfl)] at b
  exact confined.2.changes a b rfl rfl n moved

/-- The upgrade itself writes only slots that the second version knows, and the number of the version. -/
theorem moved (confined : C.old.Confined) (a : C.At asked me j (.first u)) (b : C.At asked me k (.second x (C.leaving u x) t))
    (moved : k.ledger.state.current me n ≠ j.ledger.state.current me n) :
    ¬ C.new.layout.Outside asked n ∨ C.old.Lies asked Spec.seat [] n := by
  obtain ⟨_,_,a⟩ := a
  obtain ⟨_,_,_,_,_,before,old,b⟩ := b
  refine (Classical.em (C.new.layout.Outside asked n)).elim (fun out => .inr ?_) .inl
  rw [show k.ledger.state.current me n = before.storage n from (b.exact rfl).rest n out] at moved
  obtain ⟨T,ks,lies,other⟩ := confined.changes a old rfl rfl n moved
  by_cases seat : T = Spec.seat ∧ ks = []
  · obtain ⟨rfl,rfl⟩ := seat; exact lies
  · exact absurd (update_apart seat).symm other

end Succession
end Hence.Core
