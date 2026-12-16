import FormalEVM.IR.Auto.ServiceJournalPolicy
import FormalEVM.IR.Auto.ServiceExecution
import FormalEVM.Proof.Activate
import FormalEVM.EVM.CreateAddress

/-! Link CREATE to subsequent frame requests in the same ledger. The
    constructor supplies the runtime and slots. A service policy discharges
    the child obligations without taking receipts from the caller. -/
namespace FormalEVM.IR.Auto.ServiceReplay
open World World.Execution EVM.Deployment Proof.Account
set_option maxHeartbeats 550000
attribute [local irreducible] project World.Execution.run EVM.Create.address publish initial

def ActiveResult (boot body : EVM.Bytes) (total : Nat) (p : DSL.Service.Program)
    (ready : EVM.Storage.State → DSL.State → Prop) (step : Relation DSL.State)
    (s : DSL.State) (policy : Frame → Protection) (paid : Domain)
    (l : Calls.Ledger Accounts) (sender : Address) (nonce gas : Nat) (access : AccessList)
    (inputs : List Request) : Prop :=
    let owner := EVM.Create.address sender nonce
    let j := publish l owner body (initial owner.val access)
    EVM.Deployment.run boot sender.val owner.val 0 gas access =
      .created body (initial owner.val access) (total + accessFee access) ∧
    launch boot l sender owner gas access = some j ∧
    ∃ qs k t, driveJournal j inputs = some (qs,k) ∧
      qs.map (fun q => (q.frame,q.keep)) = inputs.map (fun i => (i.frame,i.keep)) ∧
      Audit p ready step s qs t ∧ ready (project k owner) t ∧
      ∀ q ∈ qs, Receipt p ready step policy paid q

def ActiveHistory (boot body : EVM.Bytes) (base total : Nat) (p : DSL.Service.Program)
    (allowed : Domain) (ready : EVM.Storage.State → DSL.State → Prop) (step : Relation DSL.State)
    (s : DSL.State) (policy : Frame → Protection) (paid check : Domain) : Prop :=
  ∀ (l : Calls.Ledger Accounts) (sender : Address) (nonce gas : Nat) (access : AccessList)
    (inputs : List Request),
    let owner := EVM.Create.address sender nonce
    let j := publish l owner body (initial owner.val access)
    nonce < 2^64 - 1 → Calls.precompile owner = false → vacant l owner →
    max base total + accessFee access ≤ gas →
    Eligible owner allowed check j inputs →
    ActiveResult boot body total p ready step s policy paid l sender nonce gas access inputs

theorem FromCreation.activate {raw deps boot body base total p allowed ready step s policy paid check}
    (deployed : FromCreation boot body base total p allowed ready step s)
    (history : JournalHistory boot body base total p allowed ready step s policy paid)
    (safe : Safety raw deps body) (src : DSL.Service.Translation raw deps p)
    (rule : SuccessRule body p allowed ready step)
    (same : ∀ {a b : EVM.Storage.State} {z}, ready a z → b.current = a.current → ready b z)
    (covers : Sufficient body allowed ready check) :
    ActiveHistory boot body base total p allowed ready step s policy paid check := by
  intro l sender nonce gas access inputs owner j _ native free enough fit
  have img : j.ledger.code owner = body := by simp [j,publish]
  have start : j.ledger.state.current owner = (initial owner.val access).current := by simp [j,publish]
  have first : ready (project j owner) s :=
    same (a := initial owner.val access) (b := project j owner) (deployed sender.val owner gas access enough).2.1 (by unfold project; exact start)
  have series := fit.toReady safe src rule same first img native covers
  obtain ⟨created,result⟩ := history sender.val owner gas access j inputs enough img native start series
  exact ⟨created,by rw [launch,ite_eq_left free,created],result⟩

end FormalEVM.IR.Auto.ServiceReplay
