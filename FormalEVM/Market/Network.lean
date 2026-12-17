import FormalEVM.IR.Auto.ServiceAudit
import FormalEVM.Market.TotalHistory

namespace FormalEVM.Market.Replay
open Proof IR.Auto IR.Auto.ServiceReplay DSL.Exchange.Full

/-- The network result binds the source files, creation and runtime images
    and the actual recorded calls. The parsed DSL model must exist. -/
def networkSpec (lp exchange actions : List Nat) (boot body : EVM.Bytes)
    (base total : Nat) : ServiceRoots.Interface LP.Scope where
  valid := LP.Separate
  allowed := Inputs
  result := fun scope _ qs last => ∃ raw w p,
    Sources lp exchange actions raw ∧ Checked raw boot body base total w ∧
    DSL.Service.Translation actions (dependencies lp exchange) p ∧ p.valid = true ∧
    Audited p (StateAt p scope) (Applied raw w p scope) w.protection (w.funded raw body p) qs last

variable {lp exchange actions : List Nat} {boot body : EVM.Bytes} {base total : Nat}

theorem Required.networkRule (h : Required lp exchange actions boot body base total)
    (d : Bundle.Item) (same : d.image = body) (fresh : d.post = EVM.Deployment.initial d.target.val d.access) :
    (networkSpec lp exchange actions boot body base total).Rule d := by
  intro scope sep qs last record
  obtain ⟨raw,w,sources,checked,_,history⟩ := h.checked
  obtain ⟨p,src,valid⟩ := h.parsed
  have parsed := sources.translation.mp src
  have deployed := history src sep
  exact ⟨raw,w,p,sources,checked,src,valid,deployed.audited (checked.allOutcomes parsed sep)
    (deployed.reverts (checked.classifiedRule parsed sep)) (checked.fundedHistory parsed sep)
    same fresh record⟩

theorem Required.installation (h : Required lp exchange actions boot body base total) :
    Installation boot body base total := by
  obtain ⟨_,_,_,checked,_⟩ := h.checked
  exact checked.entry.creation

end FormalEVM.Market.Replay
