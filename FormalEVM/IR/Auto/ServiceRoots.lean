import FormalEVM.IR.Auto.ServiceNetwork
import FormalEVM.World.LeafHistory

/-! Interleave calls to any linked service roots in the same world. Code coverage
    and receipt production do not depend on storage independence. Projection
    back to a single service requires that committed calls to other owners
    leave that service's persistent slots alone. -/
namespace FormalEVM.IR.Auto.ServiceReplay.ServiceRoots
open World World.Execution Proof
attribute [local irreducible] run project

/-- Like Eligible, but the direct entry can select a different root at each
    step. The domain can depend on the selected owner and the credited world. -/
def Admits (roots : List Bundle.Item) (allowed check : Domain) (j : State) : List Request → Prop
  | [] => True
  | i :: rest =>
    i.payable j ∧ i.frame.owner ∈ Bundle.sites roots ∧ i.frame.codeAt = i.frame.owner ∧
      allowed (i.credit j) i.frame ∧ check (i.credit j) i.frame ∧
      ∀ o, run (i.credit j) i.frame = some o → Admits roots allowed check (i.settle j o) rest

def selected (owner : Address) (qs : List RecordedCall) :=
  qs.filter fun q => q.frame.owner == owner

def Stable (owner : Address) (qs : List RecordedCall) : Prop :=
  ∀ q ∈ qs, q.frame.owner ≠ owner → q.keep = true → q.receipt.exit.success = true →
    q.receipt.pending.ledger.state.current owner = q.entry.ledger.state.current owner

/-- A sufficient condition using only the committed parents' observation lists.
    Inspect storage owners, including under delegation, rather than code addresses. -/
def quiet (owner : Address) (qs : List RecordedCall) : Bool :=
  qs.all fun q => q.frame.owner == owner || !q.keep || !q.receipt.exit.success ||
    q.receipt.observed.all fun o => o.frame.owner != owner

private def frozen (owner : Address) (j : State) : LeafSpec Unit where
  target := owner
  accepts := fun _ => False
  ready := fun k _ => k.ledger.state.current owner = j.ledger.state.current owner
  post := fun _ _ _ _ _ => False
  transport := fun before _ same => same.trans before
  certify := fun _ _ _ denied => False.elim denied

variable {ds roots : List Bundle.Item} {j k : State} {allowed check : Domain}
  {inputs : List Request} {qs : List RecordedCall} {owner : Address}

/-- A direct graph admits arbitrary interleavings of zero-value calls
    when the domain holds independently of the credited state. -/
theorem freeCalls (fit : ∀ i ∈ inputs, i.frame.value = 0 ∧
    i.frame.owner ∈ Bundle.sites roots ∧ i.frame.codeAt = i.frame.owner ∧
    ∀ k, allowed k i.frame) : Admits roots allowed (fun _ _ => True) j inputs := by
  induction inputs generalizing j with
  | nil => trivial
  | cons i rest ih =>
    obtain ⟨zero,own,addr,ok⟩ := fit i (.head _)
    exact ⟨⟨by rw [zero]; exact Nat.zero_le _,fun _ => zero⟩,own,addr,ok _,trivial,
      fun _ _ => ih (fun _ h => fit _ (.tail _ h))⟩

theorem quiet_stable (seen : ServiceNetwork.Observed ds qs k)
    (pass : quiet owner qs = true) : Stable owner qs := by
  intro q mem away keep ok
  have avoided : (frozen owner q.entry).acceptsAll q.receipt.observed := by
    have h := List.all_eq_true.mp pass q mem
    simp [away, keep, ok] at h
    exact fun o m eq => h o m eq
  obtain ⟨_,_,_,same⟩ := (frozen owner q.entry).watch (seen.2 q mem).2
    (s := ()) (u := ()) rfl rfl away avoided
  exact same

/-- Every root can use its existing single-service theorem on exactly its
    ordered subhistory if no other committed parent changes its storage. -/
def Projects (d : Bundle.Item) (allowed : Domain) (st : EVM.Storage.State)
    (qs : List RecordedCall) (k : State) : Prop :=
  Stable d.target qs → ∃ last,
    Recorded d.image d.target allowed st (selected d.target qs) last ∧
    k.ledger.state.current d.target = last.current

private theorem prepend {i : Request} {o : Outcome} {d : Bundle.Item} {st : EVM.Storage.State}
    (same : j.ledger.state.current d.target = st.current)
    (img : j.ledger.code d.target = d.image) (native : Calls.precompile d.target = false)
    (direct : i.frame.codeAt = i.frame.owner) (domain : allowed (i.credit j) i.frame)
    (ran : run (i.credit j) i.frame = some o)
    (tail : ∀ u : EVM.Storage.State, (i.settle j o).ledger.state.current d.target = u.current →
      Projects d allowed u qs k) : Projects d allowed st (i.record j o :: qs) k := by
  intro stable
  have rest : Stable d.target qs := fun q mem => stable q (.tail _ mem)
  by_cases own : i.frame.owner = d.target
  · have installed : Installed d.image (i.credit j) i.frame :=
      ⟨direct,by rw [i.images,direct,own,img],by rw [direct,own,native]⟩
    obtain ⟨last,record,final⟩ := tail (i.record j o).after
      (own ▸ (i.stored j o).symm) rest
    refine ⟨last,?_,final⟩
    rw [selected,List.filter_cons_of_pos (by simp [Request.record, own])]
    exact .cons own installed domain (by simp [RecordedCall.before, Request.record, project,
      i.slots, own, same]) ran record
  · have carry : (i.settle j o).ledger.state.current d.target = st.current := by
      unfold Request.settle Attempt.finish
      split
      · next keep =>
        split
        · next ok =>
          exact (stable _ (.head _) own keep ok).trans (by rw [Request.record, i.slots, same])
        · rw [(i.opened j).2,same]
      · rw [(i.opened j).2,same]
    rw [selected,List.filter_cons_of_neg (by simp [Request.record,own])]
    exact tail st carry rest

/-- No per-call postcondition is required to obtain coverage, all receipts,
    preservation of the whole code map, and the watched tree for every root. -/
def Histories (roots ds : List Bundle.Item) (j : State) (check : Domain) : Prop :=
  ∀ (allowed : Domain) (inputs : List Request), Admits roots allowed check j inputs →
    ∃ qs k, driveJournal j inputs = some (qs,k) ∧
      qs.map (fun q => (q.frame,q.keep)) = inputs.map (fun i => (i.frame,i.keep)) ∧
      k.ledger.code = j.ledger.code ∧ ServiceNetwork.Observed ds qs k ∧
      (∀ q ∈ qs, allowed q.entry q.frame ∧ Coverage.Network q.entry q.frame) ∧
      ∀ d ∈ roots, Projects d allowed d.post qs k

private theorem execute (linked : ∀ d ∈ roots, ServiceNetwork d ds j check)
    (same : k.ledger.code = j.ledger.code) (fit : Admits roots allowed check k inputs) :
    ∃ qs z, driveJournal k inputs = some (qs,z) ∧
      qs.map (fun q => (q.frame,q.keep)) = inputs.map (fun i => (i.frame,i.keep)) ∧
      z.ledger.code = j.ledger.code ∧
      (∀ q ∈ qs, allowed q.entry q.frame ∧ Coverage.Network q.entry q.frame) ∧
      ∀ d ∈ roots, ∀ st : EVM.Storage.State, k.ledger.state.current d.target = st.current →
        Projects d allowed st qs z := by
  induction inputs generalizing k with
  | nil => exact ⟨[],k,rfl,rfl,same,by simp,fun _ _ st h _ => ⟨st,.nil,h⟩⟩
  | cons i rest ih =>
    obtain ⟨funds,member,direct,domain,test,tail⟩ := fit
    obtain ⟨root,mem,own⟩ := List.mem_map.mp member
    have network := (linked root mem).cover ((i.images k).trans same) (direct.trans own.symm) test
    obtain ⟨o,ran⟩ := Coverage.network_total network
    obtain ⟨qs,z,played,order,code,covered,projections⟩ :=
      ih ((Request.installed ran).trans same) (tail o ran)
    refine ⟨i.record k o :: qs,z,?_,congrArg (List.cons (i.frame,i.keep)) order,code,?_,?_⟩
    · simp only [driveJournal,funds,not_true_eq_false,ite_false,ran,bind,Option.bind,played,pure,Pure.pure]
    · intro q h
      rcases List.mem_cons.mp h with rfl|later
      · exact ⟨domain,network⟩
      · exact covered _ later
    · intro d m st h
      have net := linked d m
      exact prepend h (by rw [same,net.installed d net.root]) net.native direct domain ran
        (projections d m)

theorem certify (installed : Bundle.Installed ds j)
    (linked : ∀ d ∈ ds, ServiceNetwork d ds j check) (subset : roots ⊆ ds) :
    Histories roots ds j check := by
  intro allowed inputs fit
  have links := fun d h => linked d (subset h)
  obtain ⟨qs,k,ran,ordered,code,checked,record⟩ := execute links rfl fit
  exact ⟨qs,k,ran,ordered,code,ServiceNetwork.observe installed ran,checked,
    fun d m => record d m d.post (links d m).start⟩

/-- A service family states its own domain and conclusion. The latter can
    existentially quantify a model and include a complete inductive audit.
    A separate parameter per address allows independent key scopes. -/
structure Interface (α : Type) where
  valid : α → Prop
  allowed : α → Domain
  result : α → Bundle.Item → List RecordedCall → EVM.Storage.State → Prop

namespace Interface
variable {α : Type} (spec : Interface α) {d : Bundle.Item}

def Rule (item : Bundle.Item) : Prop :=
  ∀ a, spec.valid a → ∀ calls last,
    Recorded item.image item.target (spec.allowed a) item.post calls last →
    spec.result a item calls last

/-- The one-root theorem requires no stability condition. -/
def Single (item : Bundle.Item) (plan : List Bundle.Item) (start : State) (test : Domain) : Prop :=
  ∀ a, spec.valid a → ∀ xs, Eligible item.target (spec.allowed a) test start xs →
    ∃ calls finish last, driveJournal start xs = some (calls,finish) ∧
      calls.map (fun q => (q.frame,q.keep)) = xs.map (fun i => (i.frame,i.keep)) ∧
      spec.result a item calls last ∧ finish.ledger.state.current item.target = last.current ∧
      ServiceNetwork.Observed plan calls finish

theorem single (net : ServiceNetwork d ds j check) (rule : spec.Rule d) :
    spec.Single d ds j check := by
  intro a ok xs fit
  obtain ⟨calls,finish,last,ran,order,record,slots,observed⟩ := net.recorded fit
  exact ⟨calls,finish,last,ran,order,rule a ok _ _ record,slots,observed⟩

/-- Every selected call is admitted in its own domain, even when two
    instances of the service use different scopes. Preserve all keep bits. -/
private theorem localize (index : Address → α) {st last}
    (record : Recorded d.image d.target (fun k f => spec.allowed (index f.owner) k f) st qs last) :
    Recorded d.image d.target (spec.allowed (index d.target)) st qs last := by
  induction record with
  | nil => exact .nil
  | cons own image domain same ran _ rest =>
    exact .cons own image (by rw [← own]; exact domain) same ran rest

/-- One execution with a common code map and observed tree. The independent
    audits are conditional per root. Neither a rollback nor an outer discard
    requires a proof about any foreign storage changes it undid. -/
def Audits (items plan : List Bundle.Item) (start : State) (test : Domain) : Prop :=
  ∀ index : Address → α, ∀ xs,
    Admits items (fun k f => spec.allowed (index f.owner) k f) test start xs →
    ∃ calls finish, driveJournal start xs = some (calls,finish) ∧
      calls.map (fun q => (q.frame,q.keep)) = xs.map (fun i => (i.frame,i.keep)) ∧
      finish.ledger.code = start.ledger.code ∧ ServiceNetwork.Observed plan calls finish ∧
      (∀ q ∈ calls, Coverage.Network q.entry q.frame) ∧
      ∀ item ∈ items, spec.valid (index item.target) → Stable item.target calls →
        ∃ last, spec.result (index item.target) item (selected item.target calls) last ∧
          finish.ledger.state.current item.target = last.current

theorem audits (shared : Histories roots ds j check) (rules : ∀ item ∈ roots, spec.Rule item) :
    spec.Audits roots ds j check := by
  intro index xs fit
  obtain ⟨calls,finish,ran,order,code,seen,covered,each⟩ := shared _ xs fit
  refine ⟨calls,finish,ran,order,code,seen,fun q mem => (covered q mem).2,?_⟩
  intro item mem ok stable
  obtain ⟨last,record,slots⟩ := each item mem stable
  exact ⟨last,rules item mem _ ok _ _ (spec.localize index (d := item) record),slots⟩

end Interface

end FormalEVM.IR.Auto.ServiceReplay.ServiceRoots
