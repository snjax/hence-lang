import FormalEVM.IR.Auto.ServiceTopology
import FormalEVM.IR.Auto.ServiceExecution

namespace FormalEVM.IR.Auto.ServiceReplay
open World World.Execution Proof
attribute [local irreducible] run project

namespace ServiceNetwork
variable {d : Bundle.Item} {ds : List Bundle.Item} {j : State} {allowed check : Domain} {inputs : List Request}

/-- The DSL certificate and all child inspectors use the same receipts
    computed from the installed state after the complete deployment. -/
theorem journal {base total p ready step s policy paid}
    (net : ServiceNetwork d ds j check)
    (history : JournalHistory d.init d.image base total p allowed ready step s policy paid)
    (creator : Nat) (budget : max base total + EVM.Deployment.accessFee d.access ≤ d.limit)
    (same : d.post.current = (EVM.Deployment.initial d.target.val d.access).current)
    (fit : Eligible d.target allowed check j inputs) :
    EVM.Deployment.run d.init creator d.target.val 0 d.limit d.access =
      .created d.image (EVM.Deployment.initial d.target.val d.access)
        (total + EVM.Deployment.accessFee d.access) ∧
    ∃ qs k t, driveJournal j inputs = some (qs,k) ∧
      qs.map (fun q => (q.frame,q.keep)) = inputs.map (fun i => (i.frame,i.keep)) ∧
      Audit p ready step s qs t ∧ ready (project k d.target) t ∧
      (∀ q ∈ qs, Receipt p ready step policy paid q) ∧ Observed ds qs k := by
  obtain ⟨created,qs,k,t,ran,ordered,audit,final,receipts⟩ :=
    history creator d.target d.limit d.access j inputs budget (net.installed d net.root)
      net.native (net.start.trans same) (net.ready fit)
  exact ⟨created,qs,k,t,ran,ordered,audit,final,receipts,observe net.installed ran⟩

end ServiceNetwork
end FormalEVM.IR.Auto.ServiceReplay
