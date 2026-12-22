import Hence.IR.Auto.ServiceJournal

/-! Lift one-step forecasts to a checked sequence of service requests.
    Only the predictor sees the evolving journal. Admission checks the
    request and coverage checks each generated record once. -/
namespace Hence.IR.Auto.ServiceReplay
open World.Execution
attribute [local irreducible] run
variable {j k : State} {xs ys : List Request}

theorem driveJournal_append (j : State) (xs ys : List Request) :
    driveJournal j (xs ++ ys) =
      (do let (qs,k) ← driveJournal j xs
          let (rs,z) ← driveJournal k ys
          pure (qs ++ rs,z)) := by
  induction xs generalizing j with
  | nil =>
    simp only [List.nil_append,driveJournal,bind,Option.bind,pure,Pure.pure]
    cases driveJournal j ys <;> rfl
  | cons i xs ih =>
    simp only [List.cons_append,driveJournal]
    split
    · rfl
    cases run (i.credit j) i.frame with
    | none => rfl
    | some o =>
      simp only [bind,Option.bind,pure,Pure.pure,ih]
      cases driveJournal (i.settle j o) xs with
      | none => rfl
      | some r =>
        obtain ⟨rs,z⟩ := r
        simp only
        cases driveJournal z ys <;> rfl

namespace Series

abbrev Predictor := Request → Option (Option Outcome)

def Sound (k : State) (p : Predictor) :=
  ∀ i r, p i = some r → driveJournal k [i] = r.map (fun o => ([i.record k o],i.settle k o))

theorem Sound.orElse {k : State} {p q : Predictor} (left : Sound k p) (right : Sound k q) :
    Sound k (fun i => p i <|> q i) := by
  intro i r hit
  change (p i <|> q i) = some r at hit
  cases h : p i with
  | some o => rw [h] at hit; exact left i r (h.trans hit)
  | none => rw [h] at hit; exact right i r hit

abbrev Result := Option (List RecordedCall × State)

def guard (accept : Request → Bool) (predict : Predictor) : Predictor :=
  fun i => if accept i then predict i else none

private def loop (predict : State → Predictor) (accept : Request → Bool) (covered : RecordedCall → Bool)
    (k : State) (acc : List RecordedCall) : List Request → Option Result
  | [] => some (some (acc.reverse,k))
  | i :: rest =>
    if accept i then
      match predict k i with
      | none => none
      | some none => some none
      | some (some o) =>
        let q := i.record k o
        if covered q then loop predict accept covered (i.settle k o) (q :: acc) rest
        else none
    else none

/-- One-step correctness is required only after a covered prefix.
    Prefix execution appears solely in the proposition. -/
def Step (predict : State → Predictor) (accept : Request → Bool) (covered : RecordedCall → Bool)
    (j : State) : Prop :=
  ∀ {xs qs k}, driveJournal j xs = some (qs,k) → xs.all accept = true → qs.all covered = true →
    Sound k (guard accept (predict k))

variable {predict : State → Predictor} {accept : Request → Bool} {covered : RecordedCall → Bool}
  {acc : List RecordedCall} {r : Result}

def Valid (j : State) (xs : List Request) (r : Result)
    (accept : Request → Bool) (covered : RecordedCall → Bool) :=
  driveJournal j xs = r ∧
    ∀ qs k, r = some (qs,k) → xs.all accept = true ∧ qs.all covered = true

private theorem loop_sound (h : Step predict accept covered j)
    (past : driveJournal j xs = some (acc.reverse,k)) (ok : xs.all accept = true)
    (seen : acc.reverse.all covered = true)
    (hit : loop predict accept covered k acc ys = some r) :
    Valid j (xs ++ ys) r accept covered := by
  induction ys generalizing xs k acc with
  | nil =>
    cases Option.some.inj hit
    rw [List.append_nil]
    exact ⟨past,by rintro _ _ eq; cases eq; exact ⟨ok,seen⟩⟩
  | cons i ys ih =>
    rw [loop] at hit
    split at hit
    case isFalse => contradiction
    next admitted =>
      have step := h past ok seen i
      simp only [guard,admitted,ite_true] at step
      split at hit
      · contradiction
      next stop =>
        cases Option.some.inj hit
        have failed := step none stop
        have tail : driveJournal k (i :: ys) = none := by
          rw [show i :: ys = [i] ++ ys from rfl,driveJournal_append,failed]
          rfl
        exact ⟨by rw [driveJournal_append,past]; simp [tail],by intros; contradiction⟩
      next o one =>
        have done := step _ one
        dsimp only at hit
        split at hit
        case isFalse => contradiction
        next record =>
          rw [show xs ++ (i :: ys) = (xs ++ [i]) ++ ys by simp]
          apply ih (k:=i.settle k o) (acc:=i.record k o :: acc) _ _ _ hit
          · rw [driveJournal_append,past,List.reverse_cons]
            simp [done]
          · simp [ok,admitted]
          · simp [seen,record]

/-- An outer none declines the forecast. A returned none predicts that the
    requested sequence cannot finish. A full result includes all records
    and the final ledger after the requested settlements. -/
def drive (predict : State → Predictor) (accept : Request → Bool) (covered : RecordedCall → Bool)
    (j : State) (xs : List Request) := loop predict accept covered j [] xs

theorem sound (h : Step predict accept covered j)
    (hit : drive predict accept covered j xs = some r) : Valid j xs r accept covered :=
  loop_sound (xs:=[]) (acc:=[]) (ys:=xs) h rfl rfl rfl hit

end Series
end Hence.IR.Auto.ServiceReplay
