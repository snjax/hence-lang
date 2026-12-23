import Hence.IR.Auto.Batch.JournalFunding

/-! Resolve a next-request forecast only after checking the concrete sender
budget, ABI gate and required gas for this disposition. -/
namespace Hence.IR.Auto.Batch.JournalReplay.Participants.NextResolved
open World World.Execution ServiceReplay Timed.Calls

variable {σ : Type} {owner : Address} {k : State} {d : DSL.Fixed.Endpoint σ}
  {limit : Disposition σ → Nat} {i : Request} {r : Disposition σ}

/-- These checks exactly match the non-prediction premises of NextResolved. -/
def envelope (owner : Address) (k : State) (d : DSL.Fixed.Endpoint σ)
    (i : Request) (gas : Nat) : Prop :=
  Coverage.Direct owner i.frame ∧ i.opening.isSome = true ∧ i.payable k ∧
  ((!d.header.view) = true → i.frame.readOnly = false) ∧
  Region.sig (Pure.input i.frame) = FixedEntry.tag d.header ∧
  Region.allowed d.header.size (Pure.input i.frame) ∧ gas ≤ i.frame.gas

instance (gas : Nat) : Decidable (envelope owner k d i gas) := by
  unfold envelope Coverage.Direct
  infer_instance

/-- Only a checked prediction is returned. Reverting is an ordinary answer,
whereas an unsupported request, missing key or insufficient budget gives none. -/
def check (owner : Address) (k : State) (d : DSL.Fixed.Endpoint σ)
    (limit : Disposition σ → Nat) (i : Request) (p : Option (Disposition σ)) :=
  p.filter fun r => decide (envelope owner k d i (limit r))

theorem replay {encode : σ → List Nat} {forecast : Request → Option (Disposition σ)}
    (ok : NextResolved encode owner k d limit fun i r => forecast i = some r)
    (checked : check owner k d limit i (forecast i) = some r) :
    ∃ o, driveJournal k [i] = some ([i.record k o],i.settle k o) ∧
      o.exit.success = r.success ∧ PredictedExit encode i.frame.owner (i.credit k) r o := by
  obtain ⟨h,test⟩ := Option.filter_eq_some_iff.mp checked
  obtain ⟨direct,opened,paid,mutable,hit,full,gas⟩ := of_decide_eq_true test
  exact ok i r direct opened paid mutable hit full gas h

end Hence.IR.Auto.Batch.JournalReplay.Participants.NextResolved
