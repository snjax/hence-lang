import FormalEVM.IR.Auto.ServiceRootAudits
import FormalEVM.Market.NetworkPolicy

/-! Calls to installed tokens, registries and other peers may be interleaved
    with pool calls. Only the selected pool addresses carry this model. -/
namespace FormalEVM.Market.Replay
open World World.Execution Proof IR.Auto IR.Auto.ServiceReplay DSL.Exchange.Full

variable {lp exchange actions raw : List Nat} {boot body : EVM.Bytes} {base total : Nat}
  {roots plan : List Bundle.Item} {j : State} {check : Domain} {w : Witness}

def RootSlotAudits (lp exchange actions : List Nat) (boot body : EVM.Bytes) (base total : Nat)
    (roots plan : List Bundle.Item) (j : State) (check : Domain) : Prop :=
  ∃ raw w, Sources lp exchange actions raw ∧ Checked raw boot body base total w ∧
    (networkSpec lp exchange actions boot body base total).RootAuditsWith
      w.preservesSlots roots plan j check

/-- Select the exact permission table of the generated, checked candidate.
    The compiled root images must agree with this candidate and start fresh. -/
theorem Checked.rootAuditsWith (h : Checked raw boot body base total w)
    (sources : Sources lp exchange actions raw)
    (audits : (networkSpec lp exchange actions boot body base total).RootAudits roots plan j check)
    (linked : ∀ d ∈ roots, ServiceNetwork d plan j check)
    (images : ∀ d ∈ roots, d.image = body ∧ d.post = EVM.Deployment.initial d.target.val d.access) :
    (networkSpec lp exchange actions boot body base total).RootAuditsWith
      w.preservesSlots roots plan j check := by
  obtain ⟨p,parsed,_⟩ := (h.deliver sources).parsed
  have src := sources.translation.mp parsed
  refine ServiceRoots.Interface.rootAuditsWith _ audits ?_
  intro index xs calls k d mem sep fit ran children pass
  obtain ⟨image,post⟩ := images d mem
  have root : Checked raw boot d.image base total w := image.symm ▸ h
  have net := linked d mem
  have empty := DSL.Exchange.Valid.empty
  exact (root.slotPolicy src sep).stableOnRoots (index := index) (domain := Inputs)
    mem net.root (ServiceNetwork.observe net.installed ran) ran
    ⟨DSL.empty,(Exchange.Represents.empty _).same (net.start.trans (by rw [post]; rfl)),empty,
      DSL.Ambient.clean_empty,by rw [(root.program src).2]; exact empty.pre⟩ fit children pass

theorem Required.rootSlotAudits (h : Required lp exchange actions boot body base total)
    (audits : (networkSpec lp exchange actions boot body base total).RootAudits roots plan j check)
    (linked : ∀ d ∈ roots, ServiceNetwork d plan j check)
    (images : ∀ d ∈ roots, d.image = body ∧ d.post = EVM.Deployment.initial d.target.val d.access) :
    RootSlotAudits lp exchange actions boot body base total roots plan j check := by
  obtain ⟨raw,w,sources,checked,_⟩ := h.checked
  exact ⟨raw,w,sources,checked,checked.rootAuditsWith sources audits linked images⟩

end FormalEVM.Market.Replay
