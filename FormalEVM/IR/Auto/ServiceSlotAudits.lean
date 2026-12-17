import FormalEVM.IR.Auto.ServiceSlotPolicy

/-! Lift a verified per-image child policy into the shared multi-root
    delivery. All tests are on the actual journal, never a proposed trace. -/
namespace FormalEVM.IR.Auto.ServiceReplay.ServiceRoots.Interface
open World World.Execution Proof

variable {α : Type} (spec : Interface α) {roots ds : List Bundle.Item} {j : State} {check : Domain}

def AuditsWith (permits : Frame → Bool) (items plan : List Bundle.Item)
    (start : State) (test : Domain) : Prop :=
  ∀ index : Address → α, ∀ xs,
    Admits items (fun k f => spec.allowed (index f.owner) k f) test start xs →
    ∃ calls finish, driveJournal start xs = some (calls,finish) ∧
      ServiceNetwork.Observed plan calls finish ∧
      ∀ d ∈ items, spec.valid (index d.target) →
        ChildInputs d.target (spec.allowed (index d.target)) permits calls →
        safeVisits d.target permits calls = true →
        ∃ last, spec.result (index d.target) d (selected d.target calls) last ∧
          finish.ledger.state.current d.target = last.current

theorem auditsWith {permits : Frame → Bool}
    (audits : spec.Audits roots ds j check)
    (derive : ∀ {index : Address → α} {xs calls k} {d : Bundle.Item}, d ∈ roots →
      spec.valid (index d.target) →
      Admits roots (fun u f => spec.allowed (index f.owner) u f) check j xs →
      driveJournal j xs = some (calls,k) →
      ChildInputs d.target (spec.allowed (index d.target)) permits calls →
      safeVisits d.target permits calls = true → Stable d.target calls) :
    spec.AuditsWith permits roots ds j check := by
  intro index xs fit
  obtain ⟨calls,k,ran,_,_,observed,_,each⟩ := audits index xs fit
  refine ⟨calls,k,ran,observed,?_⟩
  intro d mem sep inputs pass
  exact each d mem sep (.inr (derive (index := index) mem sep fit ran inputs pass))

end FormalEVM.IR.Auto.ServiceReplay.ServiceRoots.Interface
