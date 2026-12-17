import FormalEVM.IR.Auto.ServiceJournal
import FormalEVM.IR.Auto.ServiceTotalHistory

/-! The public goal quantifies over inputs only. One replay supplies the
    ordered receipts, DSL state sequence and per-frame observations. -/
namespace FormalEVM.IR.Auto.ServiceReplay
open World World.Execution EVM.Deployment
attribute [local irreducible] World.Execution.run project

structure Receipt (p : DSL.Service.Program) (ready : EVM.Storage.State → DSL.State → Prop)
    (step : Relation DSL.State) (policy : Frame → Protection) (paid : Domain)
    (q : RecordedCall) : Prop where
  callbacks : (policy q.frame).holds q.entry q.frame.owner q.receipt.observed
  success : q.receipt.exit.success = true →
    ∃ a b, ready q.before a ∧ step q.entry q.frame a q.receipt b ∧
      ready q.atExit b ∧ Returned p q.entry q.frame a q.receipt b
  revert : ∀ bs, q.receipt.exit = .reverted bs → ClassifiedAt p ready q bs (policy q.frame)
  funded : paid q.entry q.frame → q.receipt.exit = .reverted [] ∨ q.receipt.exit.success = true

/-- The state after every exit is checked, including when not committed.
    With enough gas every frame has either a classified empty revert or
    a successful DSL transition. Rollback and callbacks hold at any gas. -/
def ExecutionHistory (boot body : EVM.Bytes) (base total : Nat) (p : DSL.Service.Program)
    (allowed : Domain) (ready : EVM.Storage.State → DSL.State → Prop) (step : Relation DSL.State)
    (s : DSL.State) (policy : Frame → Protection) (paid : Domain) : Prop :=
  ∀ (sender : Nat) (owner : Address) (gas : Nat) (access : AccessList) (intents : List Intent),
    max base total + accessFee access ≤ gas →
    Admissible body owner allowed (initial owner.val access) intents →
    EVM.Deployment.run boot sender owner.val 0 gas access =
      .created body (initial owner.val access) (total + accessFee access) ∧
    ∃ qs last t, play (initial owner.val access) intents = some (qs,last) ∧
      qs.map (fun q => (q.frame,q.keep)) = intents.map (fun i => (i.frame,i.keep)) ∧
      Audit p ready step s qs t ∧ ready last t ∧
      ∀ q ∈ qs, Receipt p ready step policy paid q

/-- Every subsequent call starts from the actual journal, including the
    effects on other accounts. The installed code and persistent state
    must match the deployment once at the start of the sequence. -/
def JournalHistory (boot body : EVM.Bytes) (base total : Nat) (p : DSL.Service.Program)
    (allowed : Domain) (ready : EVM.Storage.State → DSL.State → Prop) (step : Relation DSL.State)
    (s : DSL.State) (policy : Frame → Protection) (paid : Domain) : Prop :=
  ∀ (sender : Nat) (owner : Address) (gas : Nat) (access : AccessList) (j : State) (inputs : List Request),
    max base total + accessFee access ≤ gas →
    j.ledger.code owner = body → Calls.precompile owner = false →
    j.ledger.state.current owner = (initial owner.val access).current →
    ReadyJournal owner allowed j inputs →
    EVM.Deployment.run boot sender owner.val 0 gas access =
      .created body (initial owner.val access) (total + accessFee access) ∧
    ∃ qs k t, driveJournal j inputs = some (qs,k) ∧
      qs.map (fun q => (q.frame,q.keep)) = inputs.map (fun i => (i.frame,i.keep)) ∧
      Audit p ready step s qs t ∧ ready (project k owner) t ∧
      ∀ q ∈ qs, Receipt p ready step policy paid q

section
variable {boot body base total p allowed ready step s policy paid}
    (deployed : FromCreation boot body base total p allowed ready step (s : DSL.State))
    (cert : Coverage.accepts body = true)
    (callbacks : AllOutcomes body allowed policy)
    (success : ∀ {j f a o b}, step j f a o b → Returned p j f a o b)
    (reverts : RevertHistory body p allowed ready policy)
    (funding : FundedHistory body p allowed ready step policy paid)

include callbacks success reverts funding in
theorem Audit.receipts {owner access qs last t}
    (audit : Audit p ready step s qs t)
    (record : Recorded body owner allowed (initial owner.val access) qs last) :
    ∀ q ∈ qs, Receipt p ready step policy paid q := by
  intro q mem
  refine ⟨callbacks record mem,?_,fun _ => reverts record mem,?_⟩
  · intro ok
    obtain ⟨a,b,pre,applied,post⟩ := audit.successfulAt mem ok
    exact ⟨a,b,pre,applied,post,success applied⟩
  · intro enough
    rcases funding record mem enough with failed | ⟨a,b,_,_,_,result⟩
    · exact .inl failed.1
    · obtain ⟨_,_,_,_,exit⟩ := result
      exact .inr (by rw [exit]; rfl)

include deployed cert callbacks success reverts funding

theorem FromCreation.execute :
    ExecutionHistory boot body base total p allowed ready step s policy paid := by
  intro sender owner gas access intents creation fit
  obtain ⟨qs,last,ran,record,t,audit,final⟩ := deployed.play_total cert fit
  refine ⟨(deployed sender owner gas access creation).1,qs,last,t,ran,play_frames ran,audit,final,?_⟩
  exact audit.receipts callbacks success reverts funding record

theorem FromCreation.executeJournal
    (same : ∀ {a b : EVM.Storage.State} {z}, ready a z → b.current = a.current → ready b z) :
    JournalHistory boot body base total p allowed ready step s policy paid := by
  intro sender owner gas access j inputs creation img native start fit
  obtain ⟨qs,k,last,ran,ordered,record,slots⟩ := driveJournal_total cert start img native fit
  obtain ⟨created,_,history⟩ := deployed sender owner gas access creation
  obtain ⟨t,audit,final⟩ := history record
  exact ⟨created,qs,k,t,ran,ordered,audit,same final (by unfold project; exact slots),
    audit.receipts callbacks success reverts funding record⟩

end
end FormalEVM.IR.Auto.ServiceReplay
