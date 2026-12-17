import FormalEVM.IR.Auto.ServiceSlotAudits
import FormalEVM.Market.Network
import FormalEVM.Market.SlotPolicy

namespace FormalEVM.Market.Replay
open World World.Execution Proof IR.Auto IR.Auto.ServiceReplay DSL.Exchange.Full

variable {lp exchange actions : List Nat} {boot body : EVM.Bytes} {base total : Nat}
  {roots ds : List Bundle.Item} {j : State} {check : Domain}

/-- The permission table is extracted from a checked compilation of the
    supplied sources, even when calls have been renamed. -/
def SlotAudits (lp exchange actions : List Nat) (boot body : EVM.Bytes) (base total : Nat)
    (roots ds : List Bundle.Item) (j : State) (check : Domain) : Prop :=
  ∃ raw w, Sources lp exchange actions raw ∧ Checked raw boot body base total w ∧
    (networkSpec lp exchange actions boot body base total).AuditsWith
      w.preservesSlots roots ds j check

theorem Required.slotAudits (h : Required lp exchange actions boot body base total)
    (audits : (networkSpec lp exchange actions boot body base total).Audits roots ds j check)
    (linked : ∀ d ∈ roots, ServiceNetwork d ds j check)
    (images : ∀ d ∈ roots, d.image = body ∧ d.post = EVM.Deployment.initial d.target.val d.access) :
    SlotAudits lp exchange actions boot body base total roots ds j check := by
  obtain ⟨raw,w,sources,checked,_⟩ := h.checked
  obtain ⟨p,src,_⟩ := h.parsed
  refine ⟨raw,w,sources,checked,ServiceRoots.Interface.auditsWith _ audits ?_⟩
  intro index xs calls k d mem sep fit ran children pass
  obtain ⟨image,post⟩ := images d mem
  have root : Checked raw boot d.image base total w := image.symm ▸ checked
  exact root.stableOfAdmits (index := index) (sources.translation.mp src) sep (linked d mem)
    (by rw [post]; rfl) fit ran children pass

end FormalEVM.Market.Replay
