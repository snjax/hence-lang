import Hence.IR.Auto.ServiceForecast

/-! Check enough of a forecast to guarantee every requested settlement.
    The final request needs its admission check alone. Earlier calls are
    forecast to advance the ledger and check the observed footprint. -/
namespace Hence.IR.Auto.ServiceReplay.Series
open World World.Execution
attribute [local irreducible] driveJournal

def checks (predict : State → Predictor) (allow : State → Request → Bool)
    (covered : RecordedCall → Bool) (j : State) : List Request → Bool
  | [] => true
  | i :: rest =>
    allow j i && (rest.isEmpty ||
      match predict j i with
      | some (some o) => covered (i.record j o) && checks predict allow covered (i.settle j o) rest
      | _ => false)

/-- The final prediction is also definite. No condition on exit success
    or on keeping the writes is required at any step. -/
inductive Scheduled (predict : State → Predictor) (allow : State → Request → Bool) :
    State → List Request → Prop
  | nil (k) : Scheduled predict allow k []
  | cons {k i o xs} (ok : allow k i = true) (hit : predict k i = some (some o))
      (ran : driveJournal k [i] = some ([i.record k o],i.settle k o))
      (tail : Scheduled predict allow (i.settle k o) xs) : Scheduled predict allow k (i :: xs)

variable {predict : State → Predictor} {allow : State → Request → Bool}
  {accept : Request → Bool} {covered : RecordedCall → Bool}
  {j k : State} {xs past : List Request} {prev : List RecordedCall}

theorem Scheduled.ran (ok : Scheduled predict allow j xs) :
    ∃ qs z, driveJournal j xs = some (qs,z) := by
  induction ok with
  | nil k => exact ⟨[],k,by simp [driveJournal]⟩
  | @cons k i o xs _ _ done _ ih =>
    obtain ⟨qs,z,played⟩ := ih
    rw [show i :: xs = [i] ++ xs from rfl,driveJournal_append,done]
    exact ⟨i.record k o :: qs,z,by simp [played]⟩

/-- A single rule over valid prefixes supplies each guaranteed transition.
    Execution of the requested history is a conclusion only. -/
def Progress (predict : State → Predictor) (allow : State → Request → Bool)
    (accept : Request → Bool) (covered : RecordedCall → Bool) (j : State) : Prop :=
  ∀ {past prev k}, driveJournal j past = some (prev,k) →
    past.all accept = true → prev.all covered = true →
    ∀ i, allow k i = true → accept i = true ∧
      ∃ o, predict k i = some (some o) ∧ driveJournal k [i] = some ([i.record k o],i.settle k o)

private theorem extend (step : Progress predict allow accept covered j)
    (pastRun : driveJournal j past = some (prev,k)) (inside : past.all accept = true)
    (seen : prev.all covered = true) (ok : checks predict allow covered k xs = true) :
    Scheduled predict allow k xs := by
  induction xs generalizing past prev k with
  | nil => exact .nil _
  | cons i rest ih =>
    rw [checks] at ok
    obtain ⟨admit,more⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨site,o,hit,ran⟩ := step pastRun inside seen i admit
    refine .cons admit hit ran ?_
    rcases Bool.or_eq_true_iff.mp more with last | next
    · rw [List.isEmpty_iff.mp last]
      exact .nil _
    rw [hit] at next
    obtain ⟨coveredHere,tail⟩ := Bool.and_eq_true_iff.mp next
    apply ih (past:=past ++ [i]) (prev:=prev ++ [i.record k o]) _ _ _ tail
    · rw [driveJournal_append,pastRun]
      simp [ran]
    · simp [inside,site]
    · simp [seen,coveredHere]

theorem Progress.schedule (step : Progress predict allow accept covered j)
    (ok : checks predict allow covered j xs = true) :
    Scheduled predict allow j xs :=
  extend (past:=[]) (prev:=[]) step (by simp [driveJournal]) rfl rfl ok

end Hence.IR.Auto.ServiceReplay.Series
