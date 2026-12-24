import Hence.Core.Spec.Sealed
import Hence.Core.Sound.Calls

/-! What other contracts do while some methods are open leaves the sealed tables alone. -/
namespace Hence.Core
open World hiding Bytes
open World.Execution Storage Sound

variable {P : Package} {T : String} {me : Address}

/-- The methods `r` do not write the table, and their calls open no others. -/
private def Shuts (P : Package) (r : List String) (T : String) : Prop :=
  ∀ m ∈ P.spec.methods, m.name ∈ r → (∀ n ∈ m.body.during, n ∈ r) ∧ m.body.spares T = true

private theorem turn_shut {r : List String} (h : Shuts P r T) {ms : List String} (inside : ∀ n ∈ ms, n ∈ r)
    (s : Spec.State) (c : Spec.Ctx) (i : Spec.Input) :
    (P.turn (some ms) s c i).Leaves T s ∧ (P.turn (some ms) s c i).Within r := by
  unfold Package.turn Spec.reenter
  dsimp only
  split
  · next w sig args e =>
    cases e
    split
    · next named =>
      unfold Spec.enter; dsimp only
      split
      · next m e =>
        rw [e] at named
        have ⟨open_,spares⟩ := h m (List.mem_of_find?_eq_some e) (inside _ (by simpa using named))
        exact ⟨Spec.Method.same spares s args,Spec.Method.within open_ s args⟩
      · exact ⟨trivial,trivial⟩
    · exact ⟨trivial,trivial⟩
  · exact ⟨trivial,trivial⟩

private theorem moves_shut {r : List String} (h : Shuts P r T) {now : Nat} {d : Doors} {s t : Spec.State}
    (moves : P.Moves me now d s t) : (∃ ms, d = some ms ∧ ∀ n ∈ ms, n ∈ r) → Spec.Same T s t := by
  induction moves using Package.Moves.rec
    (motive_2 := fun f r' _ => ∀ s, f.Leaves T s → f.Within r → Spec.Same T s r'.state) with
  | refl => exact fun _ _ => rfl
  | @step d s t r' c i _ _ _ ihf ihr =>
    intro inside
    obtain ⟨ms,rfl,sub⟩ := inside
    have ⟨leaves,within_⟩ := turn_shut h sub s c i
    exact (ihf s leaves within_).trans (ihr ⟨ms,rfl,sub⟩)
  | done => rename_i leaves _; exact leaves
  | shut s' a _ ih => rename_i s leaves within_; exact ih s (leaves s' a) (within_ s' a)
  | window _ a _ ihm ihr =>
    rename_i leaves within_
    exact leaves.1.trans ((ihm ⟨_,rfl,within_.1⟩).trans (ihr _ (leaves.2 _ a) (within_.2 _ a)))

/-- Sealed tables keep their entries, by calls at any depth. -/
theorem Package.Moves.kept {ms : List String} {now : Nat} {s t : Spec.State} (moves : P.Moves me now (some ms) s t) :
    P.spec.Stills ms s t := by
  intro T ok
  simp only [Spec.sealed,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at ok
  refine moves_shut (r := P.spec.reach P.spec.methods.length ms) (fun m mem named => ?_) moves
    ⟨ms,rfl,fun n m => by simpa using ok.1 n m⟩
  rcases ok.2 m mem with no | ⟨a,b⟩
  · simp [named] at no
  · exact ⟨fun n m => by simpa using a n m,b⟩

end Hence.Core
