import Hence.Market.FactoryHistory
import Hence.Market.InputBook

/-! Audit the selected trading inputs at the ledger produced by the factory.
    Compute both the publication prefix and the resulting account plan once. -/
namespace Hence.Market.FactoryHistory
open IR.Auto IR.Auto.ServiceReplay Replay World World.Execution

def admitsInputs (boot : EVM.Bytes) (net : FactorySeries.Profile) (i : Input) : Bool :=
  FactoryStart.check (images boot net) i.opening i.launches i.creator i.tokens net.owner net.code
    fun j => afterSetup net j i.issues i.tokens i.creator i.participants fun k =>
      let rs := roots k i.issues
      let ps := plan k i.issues i.tokens
      i.requests.any fun xs =>
        i.participants == Book.fromInputs i.creator ps xs &&
        Book.check i.participants rs ps i.tokens k xs &&
        Book.admitsInputs rs ps i.creator i.tokens k xs

def InputAudit (boot : EVM.Bytes) (net : FactorySeries.Profile) (i : Input) : Prop :=
  Verified boot net i ∧
  ∃ j k, FactoryStart.run (images boot net) i.opening i.launches i.creator i.tokens
      net.owner net.code = some j ∧
    FactorySeries.run net j i.issues = some k ∧
    let ps := plan k i.issues i.tokens
    i.requests.map (Book.fromInputs i.creator ps) = some i.participants ∧
    Book.InputAuditAt (serviceSpecAt (initial net)).result
      (roots k i.issues) ps i.creator i.tokens k i.requests

theorem inputAudit {boot : EVM.Bytes} {net : FactorySeries.Profile} {i : Input}
    (h : Supports boot net.cfg net.code net.boot net.runtime net.make)
    (ok : admitsInputs boot net i = true) : InputAudit boot net i := by
  obtain ⟨j,ran,_,pass⟩ := FactoryStart.certify ok
  simp only [afterSetup,Bool.and_eq_true] at pass
  obtain ⟨⟨⟨safe,assets⟩,ready⟩,more⟩ := pass
  unfold FactorySeries.check at more
  split at more <;> try contradiction
  rename_i k post
  obtain ⟨xs,eq,checks⟩ := (Option.any_eq_true _ _).mp more
  simp only [Bool.and_eq_true,beq_iff_eq] at checks
  obtain ⟨⟨same,book⟩,admitted⟩ := checks
  have v : Verified boot net i := h net.owner i (by
    change accepts boot net i = true
    simp only [accepts,FactoryStart.check,ran,check,afterSetup,safe,assets,ready,
      FactorySeries.check,post,eq,Option.any,book,Bool.and_self])
  refine ⟨v,j,k,ran,post,by rw [eq,same]; rfl,?_⟩
  obtain ⟨j',r,_,_,k',p,_,progress,_⟩ := v
  obtain rfl := Option.some.inj (r.symm.trans ran)
  obtain rfl := Option.some.inj (p.symm.trans post)
  exact Book.inputAuditAt progress.covered ((Option.any_eq_true _ _).mpr ⟨xs,eq,admitted⟩)

end Hence.Market.FactoryHistory
