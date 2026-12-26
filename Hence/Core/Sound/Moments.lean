import Hence.Core.Sound.Time
import Hence.Core.Sound.Refused

/-! Fields that remember a moment are never in the future.

This follows from the text of a specification, see `Spec.stamps`, and holds in every history whose block times never
decrease. Some of the listed reasons to revert can only occur if a remembered moment is later than the block. A report
marks them, and `Package.OnTime` is the theorem behind this mark. -/
namespace Hence.Core
open EVM (Hash Bytes)
open World hiding Bytes
open World.Execution Storage Sound

variable {P : Package} {ts : List String} {me : Address} {now : Nat}

private theorem turn_past (ok : P.spec.stamped ts = true) {d : Doors} {s : Spec.State} {c : Spec.Ctx}
    (old : Spec.Past ts c.time s) (i : Spec.Input) : (P.turn d s c i).Always (Spec.Past ts c.time) := by
  unfold Package.turn
  split
  · exact Spec.enter_past ok old i
  · exact Spec.reenter_past ok _ old i

/-- No call makes such a field later than the block, by calls at any depth. -/
theorem Package.Moves.past (ok : P.spec.stamped ts = true) {d : Doors} {s t : Spec.State} (moves : P.Moves me now d s t)
    (old : Spec.Past ts now s) : Spec.Past ts now t := by
  induction moves using Package.Moves.rec
    (motive_2 := fun f r _ => f.Always (Spec.Past ts now) → Spec.Past ts now r.state) with
  | refl => exact old
  | step c i real _ _ _ ihf ihr => exact ihr (ihf (real.time ▸ turn_past ok (real.time.symm ▸ old) i))
  | done => rename_i keeps; exact keeps
  | shut s a _ ih => rename_i keeps; exact ih (keeps s a)
  | window _ a _ ihm ihr => rename_i keeps; exact ihr (keeps.2 _ a (ihm keeps.1))

theorem Package.Runs.past {f : Spec.Flow} {r : Spec.Outcome} (ok : P.spec.stamped ts = true)
    (runs : P.Runs me now f r) (keeps : f.Always (Spec.Past ts now)) : Spec.Past ts now r.state := by
  induction runs using Package.Runs.rec (motive_1 := fun _ s t _ => Spec.Past ts now s → Spec.Past ts now t) with
  | refl => rename_i old; exact old
  | step c i real _ _ _ ihf ihr => rename_i old; exact ihr (ihf (real.time ▸ turn_past ok (real.time.symm ▸ old) i))
  | done => exact keeps
  | shut s a _ ih => exact ih (keeps s a)
  | window _ a _ ihm ihr => exact ihr (keeps.2 _ a (ihm keeps.1))

/-- No remembered moment of the state is later than `now`. -/
def Package.Past (P : Package) (s : Spec.State) (now : Nat) : Prop := Spec.Past P.spec.stamps now s

theorem Package.past_lasting (P : Package) : P.Lasting P.Past where
  enter real old runs := runs.past P.spec.stamps_ok (real.time ▸ Spec.enter_past P.spec.stamps_ok (real.time.symm ▸ old) _)
  ages := Spec.Past.ages

theorem Package.past_starts (P : Package) : P.Starts P.Past := by
  intro me now c args r real _ flow
  obtain ⟨g,e,rfl⟩ := flow
  rw [show (P.spec.create c args).after [] = some (P.spec.create c args) by cases P.spec.create c args <;> rfl] at e
  have := Spec.create_past P.spec.stamps_ok c args
  rw [Option.some.inj e] at this
  exact real.time ▸ this

/-- The reasons at the positions `late` do not occur as long as block times never decrease: they need a remembered
moment that is later than the block, and in such a history there is none when a call begins. -/
structure Package.OnTime (P : Package) (late : List (List Nat)) : Prop where
  reasons : P.ReasonsOnTime late
  starts : P.Starts P.Past
  lasts : P.Lasting P.Past

theorem Package.on_time {late : List (List Nat)} {rows : List (List Spec.Revert)} (ok : P.rows late rows = true)
    (never : ∀ x ∈ P.entries.zip rows, ∀ r ∈ x.2, P.NeverOnTime x.1.1 x.1.2 r) : P.OnTime late :=
  ⟨P.reasonsOnTime ok never,P.past_starts,P.past_lasting⟩

/-- The rows that are left explain every failure of a call that the guarantee admits, if no remembered moment is later
than the block when it begins. -/
theorem Package.RefusesOnTime.explain [Hash] {asked : List Bytes} {m : Spec.Method} {rows : List Spec.Revert}
    (refuses : P.RefusesOnTime false m rows) (wf : P.layout.WellFormed) {φ : Phase} {s : Spec.State} {c : Spec.Ctx}
    {args : List Nat} {vs : List Talk} {g : Spec.Flow} (start : P.Begin false m s) (real : c.Real) (ticks : P.Ticks c.time)
    (past : Spec.Past P.spec.stamps c.time s) (walk : P.Walk asked me now φ (m.flow P.spec false s c args) vs g)
    {gone : Nat → Prop} {why : Spec.Failure} (fails : g.Fails why ∨ g.Deserts gone why) : ∃ r ∈ rows, ∃ pt, r.Holds P.spec false c m args pt why := by
  have good : P.Between false s := ⟨start.valid.1,fun _ => ⟨start.stored,start.valid⟩⟩
  obtain ⟨r,mem,_,_,pt,_,holds⟩ := refuses s c args why start real ticks past (walk.canFail wf good fails)
  exact ⟨r,mem,pt,holds⟩

end Hence.Core
