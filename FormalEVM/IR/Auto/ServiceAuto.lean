import FormalEVM.IR.Auto.ServiceRootAudits
import FormalEVM.IR.Auto.JournalTree
import FormalEVM.IR.Auto.ServiceProjection

/-! Admission of mixed histories for a source-level interface. Every root
    and every reached entry is checked in its own world. The source model
    chooses a scope per instance, including nested and rolled-back frames. -/
namespace FormalEVM.IR.Auto.ServiceReplay.ServiceRoots
open World World.Execution Proof

structure Checks {α : Type} (spec : Interface α) where
  scope : List Frame → α
  separate : List Frame → Bool
  admit : List Frame → Batch.FrameReplay.EntryCheck
  valid : ∀ {fs}, separate fs = true → spec.valid (scope fs)
  allowed : ∀ {fs k f}, admit fs k f = true → spec.allowed (scope fs) k f

namespace Checks
variable {α : Type} {spec : Interface α} (c : Checks spec)
  {items ds : List Bundle.Item} {j k : State} {xs : List Request} {qs : List RecordedCall}

def footprint (owner : Address) (qs : List RecordedCall) : List Frame :=
  qs.flatMap fun q =>
    (q.frame :: q.receipt.observed.map (·.frame)).filter (fun f => f.owner == owner)

/-- All owners in the deployment may be called directly. Only the selected
    service instances have this particular input domain. -/
def accepted (c : Checks spec) (items : List Bundle.Item) (qs : List RecordedCall)
    (u : State) (f : Frame) : Bool :=
  !(Bundle.sites items).contains f.owner || c.admit (footprint f.owner qs) u f

private def top (c : Checks spec) (items ds : List Bundle.Item) (qs : List RecordedCall) : Bool :=
  let fits := c.accepted items qs
  checkRoots ds fits qs &&
    items.all (fun d => c.separate (footprint d.target qs))

def scan (c : Checks spec) (items ds : List Bundle.Item) (qs : List RecordedCall) : Bool :=
  c.top items ds qs &&
    qs.all (fun q => Batch.FrameReplay.validates (c.accepted items qs) q.entry q.frame)

def cached (c : Checks spec) (items ds : List Bundle.Item) (qs : List RecordedCall)
    (trees : List JournalTree.Validator) : Bool :=
  c.top items ds qs && trees.all (· (c.accepted items qs))

theorem cached_eq {trees} (ran : JournalTree.collect j xs = some (qs,k,trees)) :
    c.cached items ds qs trees = c.scan items ds qs := by
  rw [cached,(JournalTree.sound ran).2,scan]

structure Admitted (c : Checks spec) (items ds : List Bundle.Item)
    (j : State) (xs : List Request) (qs : List RecordedCall) : Prop where
  roots : Admits ds (allowedRoots items (fun u f =>
    spec.allowed (c.scope (footprint f.owner qs)) u f)) Coverage.Ordinary j xs
  valid : ∀ d ∈ items, spec.valid (c.scope (footprint d.target qs))
  direct : ∀ d ∈ items, ∀ q ∈ qs, q.frame.owner = d.target → q.frame.codeAt = q.frame.owner ∧
    spec.allowed (c.scope (footprint d.target qs)) q.entry q.frame
  nested : ∀ d ∈ items, ∀ q ∈ qs, q.frame.owner ≠ d.target →
    ∀ {u : State} {f : Frame}, f.owner = d.target → Coverage.Descendant q.entry q.frame u f →
      spec.allowed (c.scope (footprint d.target qs)) u f

theorem scan.sound (played : driveJournal j xs = some (qs,k)) (pass : c.scan items ds qs = true) :
    c.Admitted items ds j xs qs := by
  simp only [scan,top,Bool.and_eq_true,List.all_eq_true] at pass
  obtain ⟨⟨direct,separate⟩,children⟩ := pass
  have ok {u f} (h : c.accepted items qs u f = true) :
      allowedRoots items (fun u f => spec.allowed (c.scope (footprint f.owner qs)) u f) u f :=
    allowedRoots.sound c.allowed h
  have covered (d) (mem : d ∈ items) (u : State) (f : Frame) (own : f.owner = d.target)
      (hit : c.accepted items qs u f = true) :
      spec.allowed (c.scope (footprint d.target qs)) u f := by
    have member : f.owner ∈ Bundle.sites items := own.symm ▸ List.mem_map_of_mem mem
    exact own ▸ (ok hit).resolve_left (fun h => h member)
  refine ⟨checkRoots.sound ok played direct,fun d mem => c.valid (separate d mem),?_,?_⟩
  · intro d mem q hq here
    have root := List.all_eq_true.mp direct q hq
    simp only [Bool.and_eq_true,beq_iff_eq] at root
    exact ⟨root.1.2,covered d mem _ _ here root.2⟩
  · intro d mem q hq away u f own node
    rcases Batch.FrameReplay.validates.sound (children q hq) node with ⟨_,rfl⟩ | hit
    · exact (away own).elim
    exact covered d mem _ _ own hit

/-- The calls delivered to each single-contract rule include visits through
    committed parents. Reentrant subtrees stay inside their entry's rule. -/
def Projected (c : Checks spec) (items ds : List Bundle.Item)
    (j : State) (xs : List Request) (qs : List RecordedCall) (k : State) : Prop :=
  c.Admitted items ds j xs qs ∧ ServiceNetwork.Observed ds qs k ∧
    ∀ d ∈ items, ∃ calls last,
      Projection.Extracts d.target qs calls ∧
      Recorded d.image d.target (spec.allowed (c.scope (footprint d.target qs))) d.post calls last ∧
      spec.result (c.scope (footprint d.target qs)) d calls last ∧
      k.ledger.state.current d.target = last.current

theorem projectAdmitted (installed : Bundle.Installed ds j)
    (linked : ∀ d ∈ ds, ServiceNetwork d ds j Coverage.Ordinary)
    (subset : items ⊆ ds) (rules : ∀ d ∈ items, spec.Rule d)
    (played : driveJournal j xs = some (qs,k)) (fit : c.Admitted items ds j xs qs) :
    c.Projected items ds j xs qs k := by
  have seen := ServiceNetwork.observe installed played
  refine ⟨fit,seen,?_⟩
  intro d mem
  obtain ⟨calls,last,ex,record,final⟩ := Projection.recorded (subset mem)
    (linked d (subset mem)).start seen played (fit.direct d mem)
    (fun q m away _ _ _ _ h _ node => fit.nested d mem q m away h node)
  exact ⟨calls,last,ex,record,rules d mem _ (fit.valid d mem) _ _ record,final⟩

theorem project (installed : Bundle.Installed ds j)
    (linked : ∀ d ∈ ds, ServiceNetwork d ds j Coverage.Ordinary)
    (subset : items ⊆ ds) (rules : ∀ d ∈ items, spec.Rule d)
    (played : driveJournal j xs = some (qs,k)) (pass : c.scan items ds qs = true) :
    c.Projected items ds j xs qs k := by
  have fit := scan.sound c played pass
  exact c.projectAdmitted installed linked subset rules played fit

end Checks
end FormalEVM.IR.Auto.ServiceReplay.ServiceRoots
