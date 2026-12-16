import FormalEVM.IR.Auto.ServiceFundedHistory
import FormalEVM.World.CodeProgress

/-! Execute the inputs of a service history. Coverage supplies a receipt
    for every parent frame, including failed and discarded invocations. -/
namespace FormalEVM.IR.Auto.ServiceReplay
open World World.Execution
attribute [local irreducible] run

structure Intent where
  entry : State
  frame : Frame
  keep : Bool

/-- Only the owner's current slots cross the invocation boundary. Transaction
    context, external state and the original slots come from the new input. -/
def submit (i : Intent) (st : EVM.Storage.State) : State :=
  let ledger := i.entry.ledger
  let accounts := ledger.state
  let current := fun addr => if addr = i.frame.owner then st.current else accounts.current addr
  {i.entry with ledger := {ledger with state := {accounts with current}}}

def Intent.record (i : Intent) (st : EVM.Storage.State) (o : Outcome) : RecordedCall :=
  ⟨submit i st, i.frame, o, i.keep⟩

/-- Keep the receipt even when an outer frame discards the state change. -/
def play (st : EVM.Storage.State) : List Intent → Option (List RecordedCall × EVM.Storage.State)
  | [] => some ([], st)
  | i :: rest =>
    match run (submit i st) i.frame with
    | none => none
    | some o =>
      let q := i.record st o
      match play q.after rest with
      | none => none
      | some (qs, last) => some (q :: qs, last)

/-- Check each actual entry, after installing the carried storage. The
    implication constrains the inputs of the tail without assuming that
    the current parent produces a receipt. -/
def Admissible (body : EVM.Bytes) (owner : Address) (allowed : Domain)
    (st : EVM.Storage.State) : List Intent → Prop
  | [] => True
  | i :: rest =>
    let j := submit i st
    i.frame.owner = owner ∧ Installed body j i.frame ∧ allowed j i.frame ∧
    Coverage.Children j i.frame ∧
    ∀ o, run j i.frame = some o → Admissible body owner allowed (i.record st o).after rest

variable {body : EVM.Bytes} {owner : Address} {allowed : Domain} {st : EVM.Storage.State}
  {intents : List Intent} {qs : List RecordedCall} {last : EVM.Storage.State}

/-- The receipt order includes failures and outer discards exactly where
    the corresponding frames occurred. -/
theorem play_frames (ran : play st intents = some (qs, last)) :
    qs.map (fun q => (q.frame, q.keep)) = intents.map (fun i => (i.frame, i.keep)) := by
  induction intents generalizing st qs with
  | nil => rw [play] at ran; cases ran; rfl
  | cons i rest ih =>
    rw [play] at ran
    split at ran <;> try contradiction
    dsimp only at ran
    split at ran <;> try contradiction
    next _ _ tail =>
      cases ran
      exact congrArg (List.cons (i.frame, i.keep)) (ih tail)

theorem play_length (ran : play st intents = some (qs, last)) : qs.length = intents.length := by
  simpa only [List.length_map] using congrArg List.length (play_frames ran)

theorem play_total (cert : Coverage.accepts body = true)
    (fit : Admissible body owner allowed st intents) :
    ∃ qs last, play st intents = some (qs, last) ∧ Recorded body owner allowed st qs last := by
  induction intents generalizing st with
  | nil => exact ⟨[], st, rfl, .nil⟩
  | cons i rest ih =>
    obtain ⟨own, img, domain, children, tail⟩ := fit
    obtain ⟨o, ran⟩ := Coverage.run_total cert img.image img.native children
    obtain ⟨qs, last, played, recorded⟩ := ih (tail o ran)
    refine ⟨i.record st o :: qs, last, ?_, .cons own img domain ?_ ran recorded⟩
    · simp only [play, ran, played]
    · simp [RecordedCall.before, Intent.record, project, submit]

open EVM.Deployment

/-- Apply the deployment certificate to a sequence supplied without any
    outcomes. The resulting record can be passed directly to FundedHistory. -/
theorem FromCreation.play_total {α : Type} {boot base total p ready step} {s : α}
    {access : AccessList} (deployed : FromCreation boot body base total p allowed ready step s)
    (cert : Coverage.accepts body = true)
    (fit : Admissible body owner allowed (initial owner.val access) intents) :
    ∃ qs last, play (initial owner.val access) intents = some (qs, last) ∧
      Recorded body owner allowed (initial owner.val access) qs last ∧
      ∃ t, Audit p ready step s qs t ∧ ready last t := by
  obtain ⟨qs, last, ran, recorded⟩ := ServiceReplay.play_total cert fit
  exact ⟨qs, last, ran, recorded, (deployed 0 owner _ access (Nat.le_refl _)).2.2 recorded⟩

end FormalEVM.IR.Auto.ServiceReplay
