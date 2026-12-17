import FormalEVM.IR.Auto.ServiceAuto
import FormalEVM.World.CodeObservations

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

private theorem member {u : State} {f : Frame} {q : RecordedCall} {owner : Address}
    (mem : q ∈ qs) (tree : Watched (Bundle.Applies ds) q.entry (start q.entry q.frame) q.receipt)
    (own : f.owner = owner) (node : Coverage.Descendant q.entry q.frame u f) :
    f ∈ footprint owner qs := by
  apply List.mem_flatMap.mpr
  refine ⟨q,mem,List.mem_filter.mpr ⟨?_,beq_iff_eq.mpr own⟩⟩
  clear own
  suffices f ∈ q.frame :: q.receipt.observed.map (·.frame) ∧
      ∃ b, Watched (Bundle.Applies ds) u (start u f) b ∧
        ∀ x ∈ b.observed, x ∈ q.receipt.observed from this.1
  induction node with
  | root => exact ⟨.head _,q.receipt,tree,fun _ h => h⟩
  | @enter _ _ _ t _ pc move ih =>
    obtain ⟨_,b,subtree,seen⟩ := ih
    cases pc.suffix subtree with
    | next op | halt op => rw [move] at op; contradiction
    | @enter _ _ _ _ a op _ _ child tail =>
      rw [move] at op
      cases op
      obtain ⟨_,obs,_⟩ := tail.observations
      rw [obs] at seen
      have sub : ∀ x ∈ (⟨t.msg.kind,t.child,a.exit,a.gasLeft⟩ :: a.observed),
          x ∈ q.receipt.observed :=
        fun _ h => seen _ (List.mem_append_left _ (List.mem_append_right _ h))
      exact ⟨.tail _ (List.mem_map.mpr ⟨_,sub _ (.head _),rfl⟩),a,child,
        fun _ h => sub _ (.tail _ h)⟩

def ReachableDomain (policy : DomainRule c) (items : List Bundle.Item) (u : State) (f : Frame) :=
  ∀ ⦃v g⦄, Coverage.Descendant u f v g → g.owner ∈ Bundle.sites items → policy.ambient v g

def Separated (c : Checks spec) (items : List Bundle.Item) (qs : List RecordedCall) : Prop :=
  ∀ d ∈ items, spec.valid (c.scope (footprint d.target qs))

/-- Strengthen the input condition using the real entries. -/
theorem entries {before after : Domain}
    (domain : Admits ds before Coverage.Ordinary j xs)
    (played : driveJournal j xs = some (qs,k))
    (ok : ∀ q ∈ qs, after q.entry q.frame) :
    Admits ds after Coverage.Ordinary j xs ∧ ∀ q ∈ qs, q.frame.codeAt = q.frame.owner := by
  induction xs generalizing j qs with
  | nil =>
    cases Option.some.inj played
    exact ⟨trivial,by simp⟩
  | cons i rest ih =>
    obtain ⟨funded,member,own,_,coverage,more⟩ := domain
    rw [driveJournal,ite_eq_right (not_not_intro funded)] at played
    obtain ⟨o,actual,tail⟩ := Option.bind_eq_some_iff.mp played
    obtain ⟨⟨rs,z⟩,ran,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases Option.some.inj eq
    obtain ⟨next,all⟩ := ih (more _ actual) ran (fun q m => ok q (.tail _ m))
    refine ⟨⟨funded,member,own,ok _ (.head _),coverage,?_⟩,List.forall_mem_cons.mpr ⟨own,all⟩⟩
    intro a h
    cases Option.some.inj (actual.symm.trans h)
    exact next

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
