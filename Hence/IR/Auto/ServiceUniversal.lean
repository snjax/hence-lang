import Hence.IR.Auto.ServiceAuto

/-! Quantify over arbitrary service requests, including empty histories.
    The model's input assumptions are separated from the execution and its
    postconditions. No sampled receipt or auxiliary replay is a premise. -/
namespace Hence.IR.Auto.ServiceReplay.ServiceRoots
open World World.Execution Proof

namespace Checks
variable {α : Type} {spec : Interface α} (c : Checks spec)
  {items ds : List Bundle.Item} {j k : State} {xs : List Request} {qs : List RecordedCall}

/-- Entry conditions can be established from the recorded footprint and
    a protocol-independent restriction on the balance and payment. -/
structure DomainRule (c : Checks spec) where
  ambient : Domain
  covers : ∀ {fs u f}, f ∈ fs → ambient u f → spec.allowed (c.scope fs) u f

def ReachableDomain (policy : DomainRule c) (items : List Bundle.Item) (u : State) (f : Frame) :=
  ∀ ⦃v g⦄, Coverage.Descendant u f v g → g.owner ∈ Bundle.sites items → policy.ambient v g

def Separated (c : Checks spec) (items : List Bundle.Item) (qs : List RecordedCall) : Prop :=
  ∀ d ∈ items, spec.valid (c.scope (footprint d.target qs))

theorem universal (policy : DomainRule c) (installed : Bundle.Installed ds j)
    (linked : ∀ d ∈ ds, ServiceNetwork d ds j Coverage.Ordinary)
    (subset : items ⊆ ds) (rules : ∀ d ∈ items, spec.Rule d)
    (domain : Admits ds (c.ReachableDomain policy items) Coverage.Ordinary j xs) :
    ∃ qs k, driveJournal j xs = some (qs,k) ∧
      qs.map (fun q => (q.frame,q.keep)) = xs.map (fun i => (i.frame,i.keep)) ∧
      k.ledger.code = j.ledger.code ∧ ServiceNetwork.Observed ds qs k ∧
      (∀ q ∈ qs, q.frame.codeAt = q.frame.owner ∧ Coverage.Network q.entry q.frame) ∧
      (c.Separated items qs → c.Projected items ds j xs qs k) := by
  obtain ⟨qs,k,played,order,code,seen,all,_⟩ :=
    certify installed linked (fun _ m => m) _ xs domain
  obtain ⟨direct,fit⟩ := c.fromEntries installed played domain (items := items)
    (fun q mem _ _ node own seen => policy.covers seen ((all q mem).1 node own))
  exact ⟨qs,k,played,order,code,seen,fun q mem => ⟨direct _ mem,(all _ mem).2⟩,
    fun sep => c.projectAdmitted installed linked subset rules played (fit sep)⟩

end Checks
end Hence.IR.Auto.ServiceReplay.ServiceRoots
