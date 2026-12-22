import Hence.IR.Auto.ServiceRootAudits
import Hence.IR.Auto.JournalTree
import Hence.IR.Auto.JournalRollback
import Hence.IR.Auto.ServiceProjection
import Hence.World.CodeObservations

/-! Admission of mixed histories for a source-level interface. Every root
    and every reached entry is checked in its own world. The source model
    chooses a scope per instance, including nested and rolled-back frames. -/
namespace Hence.IR.Auto.ServiceReplay.ServiceRoots
open World World.Execution Proof

structure Checks {α : Type} (spec : Interface α) where
  scope : List Frame → α
  separate : List Frame → Bool
  admit : Batch.FrameReplay.EntryCheck
  valid : ∀ {fs}, separate fs = true → spec.valid (scope fs)
  allowed : ∀ {fs k f}, f ∈ fs → admit k f = true → spec.allowed (scope fs) k f

namespace Checks
variable {α : Type} {spec : Interface α} (c : Checks spec)
  {items ds : List Bundle.Item} {j k : State} {xs : List Request} {qs : List RecordedCall}

def footprint (owner : Address) (qs : List RecordedCall) : List Frame :=
  qs.flatMap fun q =>
    (q.frame :: q.receipt.observed.map (·.frame)).filter (fun f => f.owner == owner)

/-- Membership follows from the watched call tree, including reverted
    children. No search through the growing journal is needed at entry. -/
theorem member {u : State} {f : Frame} {q : RecordedCall} {owner : Address}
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

/-- All owners in the deployment may be called directly. Only the selected
    service instances have this particular input domain. -/
def accepted (c : Checks spec) (items : List Bundle.Item)
    (u : State) (f : Frame) : Bool :=
  !(Bundle.sites items).contains f.owner || c.admit u f

private def top (c : Checks spec) (items ds : List Bundle.Item) (qs : List RecordedCall) : Bool :=
  let fits := c.accepted items
  checkRoots ds fits qs &&
    items.all (fun d => c.separate (footprint d.target qs))

def scan (c : Checks spec) (items ds : List Bundle.Item) (qs : List RecordedCall) : Bool :=
  c.top items ds qs &&
    qs.all (fun q => Batch.FrameReplay.validates (c.accepted items) q.entry q.frame)

def cached (c : Checks spec) (items ds : List Bundle.Item) (qs : List RecordedCall)
    (trees : List JournalTree.Validator) : Bool :=
  c.top items ds qs && trees.all (· (c.accepted items))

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

/-- An entry check may cover only the state-dependent part of admission.
    Keys can be checked separately on the recorded footprint. -/
def visits (items : List Bundle.Item) (check : Batch.FrameReplay.EntryCheck)
    (qs : List RecordedCall) : Bool :=
  let accept := fun u f => !(Bundle.sites items).contains f.owner || check u f
  qs.all fun q => accept q.entry q.frame && Batch.FrameReplay.validates accept q.entry q.frame

theorem visits.sound {check : Batch.FrameReplay.EntryCheck} (pass : visits items check qs = true)
    {q : RecordedCall} (mem : q ∈ qs) {u f} (node : Coverage.Descendant q.entry q.frame u f)
    (here : f.owner ∈ Bundle.sites items) : check u f = true := by
  obtain ⟨top,children⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp pass q mem)
  rcases Batch.FrameReplay.validates.sound children node with ⟨rfl,rfl⟩ | hit
  · simpa only [List.contains_iff_mem.mpr here,Bool.not_true,Bool.false_or] using top
  · simpa only [List.contains_iff_mem.mpr here,Bool.not_true,Bool.false_or] using hit

/-- Recover admission on an executed history, without requiring static
    coverage of every installed image. The domain rule sees the actual
    credited state and the membership of that frame in the footprint. -/
theorem fromEntries {before : Domain} (installed : Bundle.Installed ds j)
    (played : driveJournal j xs = some (qs,k))
    (domain : Admits ds before Coverage.Ordinary j xs)
    (allow : ∀ q ∈ qs, ∀ ⦃u f⦄, Coverage.Descendant q.entry q.frame u f →
      f.owner ∈ Bundle.sites items → f ∈ footprint f.owner qs →
      spec.allowed (c.scope (footprint f.owner qs)) u f) :
    (∀ q ∈ qs, q.frame.codeAt = q.frame.owner) ∧
    ((∀ d ∈ items, spec.valid (c.scope (footprint d.target qs))) → c.Admitted items ds j xs qs) := by
  have seen := ServiceNetwork.observe installed played
  have cover (q : RecordedCall) (mem : q ∈ qs) {u f}
      (node : Coverage.Descendant q.entry q.frame u f) (own : f.owner ∈ Bundle.sites items) :=
    allow q mem node own (member mem (seen.2 _ mem).2 rfl node)
  have ready (q : RecordedCall) (mem : q ∈ qs) :
      allowedRoots items (fun v g => spec.allowed (c.scope (footprint g.owner qs)) v g) q.entry q.frame := by
    by_cases h : q.frame.owner ∈ Bundle.sites items
    · exact .inr (cover _ mem .root h)
    · exact .inl h
  obtain ⟨inputs,direct⟩ := entries domain played ready
  refine ⟨direct,fun separate => ⟨inputs,separate,?_,?_⟩⟩
  · intro d m q mem own
    exact ⟨direct _ mem,own ▸ cover _ mem .root (own.symm ▸ List.mem_map_of_mem m)⟩
  · intro d m q mem _ u f own node
    exact own ▸ cover _ mem node (own.symm ▸ List.mem_map_of_mem m)

theorem scan.sound (installed : Bundle.Installed ds j)
    (played : driveJournal j xs = some (qs,k)) (pass : c.scan items ds qs = true) :
    c.Admitted items ds j xs qs := by
  simp only [scan,top,Bool.and_eq_true,List.all_eq_true] at pass
  obtain ⟨⟨direct,separate⟩,children⟩ := pass
  have admitted := checkRoots.sound (allowed := fun u f => c.accepted items u f = true)
    (fun h => h) played direct
  have passed : visits items c.admit qs = true :=
    List.all_eq_true.mpr fun q mem => Bool.and_eq_true_iff.mpr
      ⟨(Bool.and_eq_true_iff.mp (List.all_eq_true.mp direct _ mem)).2,children q mem⟩
  exact (c.fromEntries installed played admitted (items := items)
    (fun _ mem _ _ node here seen => c.allowed seen (visits.sound passed mem node here))).2
    (fun d mem => c.valid (separate d mem))

/-- The calls delivered to each single-contract rule include visits through
    committed parents. Reentrant subtrees stay inside their entry's rule.
    Atomicity covers the entire network, including discarded branches. -/
structure Projected (c : Checks spec) (items ds : List Bundle.Item)
    (j : State) (xs : List Request) (qs : List RecordedCall) (k : State) : Prop where
  admitted : c.Admitted items ds j xs qs
  observed : ServiceNetwork.Observed ds qs k
  atomic : Atomic j xs qs k
  history : ∀ d ∈ items, ∃ calls last,
      Projection.Extracts d.target qs calls ∧
      Recorded d.image d.target (spec.allowed (c.scope (footprint d.target qs))) d.post calls last ∧
      spec.result (c.scope (footprint d.target qs)) d calls last ∧
      k.ledger.state.current d.target = last.current

/-- A journal already checked by the interpreter needs the actual storage
    of each root at entry. This also covers initialization by earlier calls. -/
theorem projectAdmittedAt (installed : Bundle.Installed ds j)
    (start : ∀ d ∈ items, j.ledger.state.current d.target = d.post.current)
    (subset : items ⊆ ds) (rules : ∀ d ∈ items, spec.Rule d)
    (played : driveJournal j xs = some (qs,k)) (fit : c.Admitted items ds j xs qs) :
    c.Projected items ds j xs qs k := by
  have seen := ServiceNetwork.observe installed played
  refine ⟨fit,seen,atomic played,?_⟩
  intro d mem
  obtain ⟨calls,last,ex,record,final⟩ := Projection.recorded (subset mem)
    (start d mem) seen played (fit.direct d mem)
    (fun q m away _ _ _ _ h _ node => fit.nested d mem q m away h node)
  exact ⟨calls,last,ex,record,rules d mem _ (fit.valid d mem) _ _ record,final⟩

theorem projectAdmitted (installed : Bundle.Installed ds j)
    (linked : ∀ d ∈ ds, ServiceNetwork d ds j Coverage.Ordinary)
    (subset : items ⊆ ds) (rules : ∀ d ∈ items, spec.Rule d)
    (played : driveJournal j xs = some (qs,k)) (fit : c.Admitted items ds j xs qs) :
    c.Projected items ds j xs qs k :=
  c.projectAdmittedAt installed (fun d h => (linked d (subset h)).start) subset rules played fit

theorem project (installed : Bundle.Installed ds j)
    (linked : ∀ d ∈ ds, ServiceNetwork d ds j Coverage.Ordinary)
    (subset : items ⊆ ds) (rules : ∀ d ∈ items, spec.Rule d)
    (played : driveJournal j xs = some (qs,k)) (pass : c.scan items ds qs = true) :
    c.Projected items ds j xs qs k := by
  have fit := scan.sound c installed played pass
  exact c.projectAdmitted installed linked subset rules played fit

end Checks
end Hence.IR.Auto.ServiceReplay.ServiceRoots
