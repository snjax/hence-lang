import FormalEVM.IR.Auto.ServiceAuto

/-! Quantify over arbitrary service requests, including empty histories.
    The model's input assumptions are separated from the execution and its
    postconditions. No sampled receipt or auxiliary replay is a premise. -/
namespace FormalEVM.IR.Auto.ServiceReplay.ServiceRoots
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
  have cover (u : State) (f : Frame) (q : RecordedCall) (mem : q ∈ qs)
      (node : Coverage.Descendant q.entry q.frame u f) (own : f.owner ∈ Bundle.sites items) :
      spec.allowed (c.scope (footprint f.owner qs)) u f :=
    policy.covers (member mem (seen.2 _ mem).2 rfl node) ((all q mem).1 node own)
  have ready (q : RecordedCall) (mem : q ∈ qs) :
      allowedRoots items (fun v g => spec.allowed (c.scope (footprint g.owner qs)) v g) q.entry q.frame := by
    by_cases h : q.frame.owner ∈ Bundle.sites items
    · exact .inr (cover _ _ _ mem .root h)
    · exact .inl h
  obtain ⟨inputs,direct⟩ := entries domain played ready
  refine ⟨qs,k,played,order,code,seen,fun q mem => ⟨direct _ mem,(all _ mem).2⟩,?_⟩
  intro sep
  have fit : c.Admitted items ds j xs qs := by
    refine ⟨inputs,sep,?_,?_⟩
    · intro d m q mem own
      exact ⟨direct _ mem,own ▸ cover _ _ _ mem .root (own.symm ▸ List.mem_map_of_mem m)⟩
    · intro d m q mem _ u f own node
      exact own ▸ cover _ _ _ mem node (own.symm ▸ List.mem_map_of_mem m)
  exact c.projectAdmitted installed linked subset rules played fit

end Checks
end FormalEVM.IR.Auto.ServiceReplay.ServiceRoots
