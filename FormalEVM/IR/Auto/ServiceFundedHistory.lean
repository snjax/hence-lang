import FormalEVM.IR.Auto.ServiceRevertHistory
import FormalEVM.IR.Auto.ServiceReturn

namespace FormalEVM.IR.Auto.ServiceReplay
open World World.Execution EVM.Deployment

/-- A funded recorded call either rolls back with the classified DSL failure
    (or the entry lock), or returns the bytes specified by the verified step.
    The outer frame may discard either outcome. -/
def FundedHistory (body : EVM.Bytes) (p : DSL.Service.Program) (allowed : Domain)
    (ready : EVM.Storage.State → DSL.State → Prop) (step : Relation DSL.State)
    (policy : Frame → Protection) (paid : Domain) : Prop :=
  ∀ {owner : Address} {qs : List RecordedCall} {access : AccessList} {last q},
    Recorded body owner allowed (initial owner.val access) qs last →
    q ∈ qs → paid q.entry q.frame →
      (q.receipt.exit = .reverted [] ∧ ClassifiedAt p ready q [] (policy q.frame)) ∨
      ∃ a b, ready q.before a ∧ step q.entry q.frame a q.receipt b ∧
        ready q.atExit b ∧ Returned p q.entry q.frame a q.receipt b

theorem FromCreation.funded {boot body base total p allowed ready step s policy paid}
    (deployed : FromCreation boot body base total p allowed ready step (s : DSL.State))
    (rule : RevertRule body p allowed ready policy)
    (success : ∀ {j f a o b}, step j f a o b → Returned p j f a o b)
    (funding : ∀ {j f a o}, Installed body j f → allowed j f → ready (project j f.owner) a →
      paid j f → run j f = some o →
      o.exit = .reverted [] ∨ ∃ data, o.exit = .returned data) :
    FundedHistory body p allowed ready step policy paid := by
  intro owner qs access last q record mem gas
  obtain ⟨_,audit,_⟩ := (deployed 0 owner _ access (Nat.le_refl _)).2.2 record
  obtain ⟨_,_,img,fit,pre,ran,_⟩ := audit.entryAt record mem
  rcases funding img fit pre gas ran with stop | ⟨data,ok⟩
  · exact .inl ⟨stop,audit.revertAt record rule mem stop⟩
  · obtain ⟨a,b,start,applied,finish⟩ := audit.successfulAt mem (by rw [ok]; rfl)
    exact .inr ⟨a,b,start,applied,finish,success applied⟩
end FormalEVM.IR.Auto.ServiceReplay
