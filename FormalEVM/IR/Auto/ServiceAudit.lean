import FormalEVM.IR.Auto.ServiceNetwork
import FormalEVM.IR.Auto.ServiceRoots
import FormalEVM.IR.Auto.ServiceFundedHistory
import FormalEVM.IR.Auto.ServiceInstall

/-! Preserve every guarantee of an independently compiled service when its
    receipts are selected out of a network history. -/
namespace FormalEVM.IR.Auto.ServiceReplay
open Proof World World.Execution EVM.Deployment

structure Audited (p : DSL.Service.Program) (ready : EVM.Storage.State → DSL.State → Prop)
    (step : Relation DSL.State) (policy : Frame → Protection) (paid : Domain)
    (qs : List RecordedCall) (last : EVM.Storage.State) : Prop where
  history : ∃ t, Audit p ready step DSL.empty qs t ∧ ready last t
  protectedCalls : ∀ q ∈ qs, (policy q.frame).holds q.entry q.frame.owner q.receipt.observed
  reverts : ∀ q ∈ qs, ∀ bs, q.receipt.exit = .reverted bs →
    ClassifiedAt p ready q bs (policy q.frame)
  funded : ∀ q ∈ qs, paid q.entry q.frame →
    (q.receipt.exit = .reverted [] ∧ ClassifiedAt p ready q [] (policy q.frame)) ∨
    ∃ a b, ready q.before a ∧ step q.entry q.frame a q.receipt b ∧
      ready q.atExit b ∧ Returned p q.entry q.frame a q.receipt b

theorem FromCreation.audited {boot body base total p allowed ready step policy paid}
    (created : FromCreation boot body base total p allowed ready step DSL.empty)
    (protectedCalls : AllOutcomes body allowed policy)
    (reverted : RevertHistory body p allowed ready policy)
    (funded : FundedHistory body p allowed ready step policy paid)
    {d : Bundle.Item} (same : d.image = body) (fresh : d.post = initial d.target.val d.access)
    {qs last} (record : Recorded d.image d.target allowed d.post qs last) :
    Audited p ready step policy paid qs last := by
  rw [same,fresh] at record
  exact ⟨(created 0 d.target _ d.access (Nat.le_refl _)).2.2 record,
    fun _ mem => protectedCalls record mem,fun _ mem _ stop => reverted record mem stop,
    fun _ mem fee => funded record mem fee⟩

theorem Installation.receipt {boot body base total} (h : Installation boot body base total)
    (sender target : Address) (gas : Nat) (access : AccessList)
    (ok : max base total + accessFee access ≤ gas) :
    EVM.Deployment.run boot sender.val target.val 0 gas access =
      .created body (initial target.val access) (total + accessFee access) := by
  rw [h,ite_eq_left rfl,install,ite_eq_right (by omega),ite_eq_right (by omega)]

end FormalEVM.IR.Auto.ServiceReplay
