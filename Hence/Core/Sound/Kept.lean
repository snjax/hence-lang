import Hence.Core.Spec.Latched
import Hence.Core.Sound.Calls

/-! What other contracts do while some methods are open leaves the sealed tables alone. -/
namespace Hence.Core
open World hiding Bytes
open World.Execution Storage Sound

variable {P : Package} {T : String} {me : Address}

/-- The methods `r` do not write the table, and their calls open no others. -/
private def Shuts (P : Package) (r : List String) (T : String) : Prop :=
  ∀ m ∈ P.spec.methods ++ P.spec.receive.toList, m.name ∈ r → (∀ n ∈ m.body.during, n ∈ r) ∧ m.body.spares T = true

private theorem turn_shut {r : List String} (h : Shuts P r T) {ms : List String} (inside : ∀ n ∈ ms, n ∈ r)
    (s : Spec.State) (c : Spec.Ctx) (i : Spec.Input) :
    (P.turn (some ms) s c i).Leaves T s ∧ (P.turn (some ms) s c i).Within r := by
  unfold Package.turn Spec.reenter
  dsimp only
  split
  · next named =>
    unfold Spec.found at named
    unfold Spec.enter
    split at named
    · dsimp only
      split
      · next m e =>
        rw [e] at named
        have ⟨open_,spares⟩ := h m (List.mem_append_left _ (List.mem_of_find?_eq_some e)) (inside _ (by simpa using named))
        exact ⟨Spec.Method.same spares s _,Spec.Method.within open_ s _⟩
      · exact ⟨trivial,trivial⟩
    · dsimp only
      split
      · next m e =>
        rw [e] at named
        have ⟨open_,spares⟩ := h m (List.mem_append_right _ (by simp [e])) (inside _ (by simpa using named))
        exact ⟨Spec.Method.same spares s _,Spec.Method.within open_ s _⟩
      · exact ⟨trivial,trivial⟩
    · exact ⟨trivial,trivial⟩
  · exact ⟨trivial,trivial⟩

private theorem moves_shut {r : List String} (locked : P.guard ≠ none) (h : Shuts P r T) {now : Nat} {d : Doors} {s t : Spec.State}
    (moves : P.Moves me now d s t) : (∃ ms, d = some ms ∧ ∀ n ∈ ms, n ∈ r) → Spec.Same T s t := by
  induction moves using Package.Moves.rec
    (motive_2 := fun f r' _ => ∀ s, f.Leaves T s → f.Within r → Spec.Same T s r'.state) with
  | refl => exact fun _ _ => rfl
  | @step d s t r' c i _ _ _ _ ihf ihr =>
    intro inside
    obtain ⟨ms,rfl,sub⟩ := inside
    have ⟨leaves,within_⟩ := turn_shut h sub s c i
    exact (ihf s leaves within_).trans (ihr ⟨ms,rfl,sub⟩)
  | done => rename_i leaves _; exact leaves
  | shut s' a _ ih => rename_i s leaves within_; exact ih s (leaves s' a) (within_ s' a)
  | window _ a _ ihm ihr =>
    rename_i leaves within_
    exact leaves.1.trans ((ihm ⟨_,Package.doors_some locked _,within_.1⟩).trans (ihr _ (leaves.2 _ a) (within_.2 _ a)))

/-- Everything that happens in one transaction, by calls at any depth. -/
theorem Package.Moves.fixed (h : P.spec.fixed T = true) {now : Nat} {d : Doors} {s t : Spec.State}
    (moves : P.Moves me now d s t) : Spec.Same T s t := by
  induction moves using Package.Moves.rec (motive_2 := fun f r _ => ∀ s, f.Leaves T s → Spec.Same T s r.state) with
  | refl => exact fun _ => rfl
  | @step d s t r c i _ _ _ _ ihf ihr =>
    refine (ihf s ?_).trans ihr
    have enter := Spec.fixed_leaves h s c i
    unfold Package.turn
    split
    · exact enter
    · unfold Spec.reenter
      split
      · split
        · exact enter
        · trivial
      · trivial
  | done => rename_i s leaves; exact leaves
  | shut s' a _ ih => rename_i s leaves; exact ih s (leaves s' a)
  | window _ a _ ihm ihr => rename_i s leaves; exact leaves.1.trans (ihm.trans (ihr _ (leaves.2 _ a)))

/-- Behind a closed lock in the storage nothing changes, by calls at any depth, whichever methods are open. -/
theorem Package.Moves.latched {es : List Spec.Expr} (h : P.spec.latched es T = true) {now : Nat} {d : Doors} {s t : Spec.State}
    (moves : P.Moves me now d s t) (shut : Spec.Shut es s) : ∀ X ∈ Spec.behind es T, Spec.Same X s t := by
  have flat : ∀ e ∈ es, e.flat = true := by
    simp only [Spec.latched,Bool.and_eq_true,List.all_eq_true] at h; exact h.1.1
  induction moves using Package.Moves.rec
    (motive_2 := fun f r _ => ∀ s, Spec.Shut es s → (∀ X ∈ Spec.behind es T, f.Leaves X s) →
      ∀ X ∈ Spec.behind es T, Spec.Same X s r.state) with
  | refl => exact fun _ _ _ => rfl
  | @step d s t r c i _ _ _ _ ihf ihr =>
    have one := ihf s shut fun X m => by
      have enter := Spec.latched_leaves h shut c i X m
      unfold Package.turn
      split
      · exact enter
      · unfold Spec.reenter
        split
        · split
          · exact enter
          · trivial
        · trivial
    exact fun X m => (one X m).trans (ihr (shut.same flat one) X m)
  | done => rename_i s _ leaves X m; exact leaves X m
  | shut s' a _ ih => rename_i s shut leaves X m; exact ih s shut (fun X m => leaves X m s' a) X m
  | window _ a _ ihm ihr =>
    rename_i s shut leaves X m
    have here := shut.same flat fun X m => (leaves X m).1
    have during := ihm here
    exact (leaves X m).1.trans ((during X m).trans (ihr _ (here.same flat during) (fun X m => (leaves X m).2 _ a) X m))

/-- Sealed tables keep their entries, by calls at any depth. Without a lock everything is open, `receive` included. -/
theorem Package.Moves.kept {ms : List String} (names : P.Names ms) {now : Nat}
    {s t : Spec.State} (moves : P.Moves me now (P.doors ms) s t) : P.spec.Stills ms s t := by
  refine ⟨?_,fun es T ok shut => moves.latched ok shut⟩
  intro T ok
  simp only [Spec.sealed,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨inside,each⟩ := ok
  by_cases free : P.guard = none
  · refine moves.fixed ?_
    have spares (m) (mem : m ∈ P.spec.methods ++ P.spec.receive.toList) : m.body.spares T = true := by
      rcases each m mem with no | ⟨_,spares⟩
      · rw [inside _ (names free m mem)] at no; cases no
      · exact spares
    simp only [Spec.fixed,Bool.and_eq_true,List.all_eq_true]
    refine ⟨fun m mem => spares m (List.mem_append_left _ mem),?_⟩
    cases r : P.spec.receive with
    | none => rfl
    | some m => exact spares m (List.mem_append_right _ (by rw [r]; exact List.mem_singleton_self m))
  rw [Package.doors_some free] at moves
  refine moves_shut (r := P.spec.reach P.spec.methods.length ms) free (fun m mem named => ?_) moves
    ⟨ms,rfl,fun n m => by simpa using inside n m⟩
  rcases each m mem with no | ⟨a,b⟩
  · simp [named] at no
  · exact ⟨fun n m => by simpa using a n m,b⟩

end Hence.Core
