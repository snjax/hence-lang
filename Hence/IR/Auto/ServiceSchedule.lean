import Hence.IR.Auto.ServiceForecast

/-! Check enough of a forecast to guarantee every requested settlement.
    A final check can inspect the last frame without computing its result.
    Earlier calls are forecast to advance the ledger and check the observed footprint. -/
namespace Hence.IR.Auto.ServiceReplay.Series
open World World.Execution
attribute [local irreducible] driveJournal

def checksWith (predict : State → Predictor) (allow : State → Request → Bool)
    (covered : RecordedCall → Bool) (finish : State → Request → Bool) (j : State) :
    List Request → Bool
  | [] => true
  | i :: rest =>
    allow j i && (if rest.isEmpty then finish j i else
      match predict j i with
      | some (some o) =>
        covered (i.record j o) && checksWith predict allow covered finish (i.settle j o) rest
      | _ => false)

def checks (predict : State → Predictor) (allow : State → Request → Bool)
    (covered : RecordedCall → Bool) :=
  checksWith predict allow covered (fun _ _ => true)

/-- The final prediction is also definite. No condition on exit success
    or on keeping the writes is required at any step. -/
inductive Scheduled (predict : State → Predictor) (allow : State → Request → Bool) :
    State → List Request → Prop
  | nil (k) : Scheduled predict allow k []
  | cons {k i o xs} (ok : allow k i = true) (hit : predict k i = some (some o))
      (ran : driveJournal k [i] = some ([i.record k o],i.settle k o))
      (tail : Scheduled predict allow (i.settle k o) xs) : Scheduled predict allow k (i :: xs)

variable {predict : State → Predictor} {allow : State → Request → Bool}
  {finish : State → Request → Bool} {accept : Request → Bool} {covered : RecordedCall → Bool}
  {j k : State} {xs past : List Request} {prev : List RecordedCall}

theorem checksWith.basic (ok : checksWith predict allow covered finish j xs = true) :
    checks predict allow covered j xs = true := by
  unfold checks
  induction xs generalizing j with
  | nil => rfl
  | cons i xs ih =>
    rw [checksWith] at ok ⊢
    obtain ⟨admit,more⟩ := Bool.and_eq_true_iff.mp ok
    refine Bool.and_eq_true_iff.mpr ⟨admit,?_⟩
    split
    · rfl
    next nonempty =>
      rw [ite_eq_right nonempty] at more
      split at more
      next _ _ =>
        obtain ⟨here,rest⟩ := Bool.and_eq_true_iff.mp more
        exact Bool.and_eq_true_iff.mpr ⟨here,ih rest⟩
      · contradiction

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
    (seen : prev.all covered = true) (ok : checksWith predict allow covered finish k xs = true) :
    Scheduled predict allow k xs := by
  induction xs generalizing past prev k with
  | nil => exact .nil _
  | cons i rest ih =>
    rw [checksWith] at ok
    obtain ⟨admit,more⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨site,o,hit,ran⟩ := step pastRun inside seen i admit
    refine .cons admit hit ran ?_
    split at more
    next last =>
      rw [List.isEmpty_iff.mp last]
      exact .nil _
    rw [hit] at more
    obtain ⟨coveredHere,tail⟩ := Bool.and_eq_true_iff.mp more
    apply ih (past:=past ++ [i]) (prev:=prev ++ [i.record k o]) _ _ _ tail
    · rw [driveJournal_append,pastRun]
      simp [ran]
    · simp [inside,site]
    · simp [seen,coveredHere]

theorem Progress.schedule (step : Progress predict allow accept covered j)
    (ok : checksWith predict allow covered finish j xs = true) :
    Scheduled predict allow j xs :=
  extend (past:=[]) (prev:=[]) step (by simp [driveJournal]) rfl rfl ok

/-- The finish check need only cover the record of an actual last step.
    No receipt or final state is required as input to the checker. -/
theorem Scheduled.records (steps : Scheduled predict allow j xs)
    (ok : checksWith predict allow covered finish j xs = true)
    (inside : ∀ k i, allow k i = true → accept i = true)
    (last : ∀ k i o, finish k i = true →
      driveJournal k [i] = some ([i.record k o],i.settle k o) →
      covered (i.record k o) = true) :
    ∃ qs z, driveJournal j xs = some (qs,z) ∧ xs.all accept = true ∧ qs.all covered = true := by
  induction steps with
  | nil k => exact ⟨[],k,by simp [driveJournal],rfl,rfl⟩
  | @cons k i o xs admit hit done _ ih =>
    rw [checksWith] at ok
    have more := (Bool.and_eq_true_iff.mp ok).2
    have both : covered (i.record k o) = true ∧
        checksWith predict allow covered finish (i.settle k o) xs = true := by
      split at more
      next empty =>
        rw [List.isEmpty_iff.mp empty]
        exact ⟨last _ _ _ more done,rfl⟩
      rw [hit] at more
      exact Bool.and_eq_true_iff.mp more
    obtain ⟨qs,z,ran,sites,seen⟩ := ih both.2
    refine ⟨i.record k o :: qs,z,?_,by simp [inside k i admit,sites],by simp [both.1,seen]⟩
    rw [show i :: xs = [i] ++ xs from rfl,driveJournal_append,done]
    simp [ran]

end Hence.IR.Auto.ServiceReplay.Series
