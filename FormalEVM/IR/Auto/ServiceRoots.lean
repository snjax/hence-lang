import FormalEVM.IR.Auto.ServiceTopology
import FormalEVM.World.GateStatic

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

theorem Admits.mapDomain {roots : List Bundle.Item} {before after check : Domain} {j : State}
    {xs : List Request} (h : Admits roots before check j xs)
    (le : ∀ v f, before v f → after v f) : Admits roots after check j xs := by
  induction xs generalizing j with
  | nil => exact trivial
  | cons i xs ih =>
    obtain ⟨pay,site,own,ok,cov,rest⟩ := h
    exact ⟨pay,site,own,le _ _ ok,cov,fun o ran => ih (rest o ran)⟩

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

variable {ds roots : List Bundle.Item} {j k : State} {allowed check : Domain}
  {inputs : List Request} {qs : List RecordedCall} {owner : Address}

/-- A direct graph admits arbitrary interleavings of zero-value, fee-free calls
    when the domain holds independently of the credited state. -/
theorem freeCalls (fit : ∀ i ∈ inputs, i.free ∧
    i.frame.owner ∈ Bundle.sites roots ∧ i.frame.codeAt = i.frame.owner ∧
    ∀ k, allowed k i.frame) : Admits roots allowed (fun _ _ => True) j inputs := by
  induction inputs generalizing j with
  | nil => trivial
  | cons i rest ih =>
    obtain ⟨zero,own,addr,ok⟩ := fit i (.head _)
    exact ⟨zero.payable _,own,addr,ok _,trivial,
      fun _ _ => ih (fun _ h => fit _ (.tail _ h))⟩

/-- Pure filter on the observed frames. Failed visits and entire static
    subtrees cannot commit a write. Passing a writable child requires a
    proof about its code in addition to this filter. -/
def safeVisits (owner : Address) (permits : Frame → Bool) (qs : List RecordedCall) : Bool :=
  qs.all fun q => q.frame.owner == owner || !q.keep || !q.receipt.exit.success ||
    q.receipt.observed.all fun o => o.frame.owner != owner || !o.exit.success ||
      o.frame.readOnly || permits o.frame

/-- Needed only at the first entry into this owner from a different owner.
    The initial slots can carry an established invariant. The admitted child
    may execute arbitrary callbacks, whose effects its own rule must cover. -/
def Preserves (ds : List Bundle.Item) (owner : Address) (permits : Frame → Bool)
    (qs : List RecordedCall) : Prop :=
  ∀ q ∈ qs, q.frame.owner ≠ owner → q.keep = true → q.receipt.exit.success = true →
    ∀ {j : State} {f : Frame} {a : Outcome}, f.owner = owner → f.codeAt = f.owner →
      f.readOnly = false → permits f = true → a.exit.success = true →
      (∃ o ∈ q.receipt.observed, o.frame = f ∧ o.exit = a.exit) →
      Coverage.Descendant q.entry q.frame j f →
      j.ledger.state.current owner = q.entry.ledger.state.current owner →
      Bundle.Applies ds j f a → Executed j f a →
      a.pending.ledger.state.current owner = j.ledger.state.current owner

/-- A rule about an installed image can be applied without a supplied child
    receipt or a separate assertion about the code at its dynamic address. -/
theorem Preserves.of_rule {d : Bundle.Item} {permits : Frame → Bool} (member : d ∈ ds)
    (rule : ∀ q ∈ qs, q.frame.owner ≠ d.target → q.keep = true → q.receipt.exit.success = true →
      ∀ {j : State} {f : Frame} {a : Outcome}, f.owner = d.target → Installed d.image j f →
        f.readOnly = false → permits f = true → a.exit.success = true →
        (∃ o ∈ q.receipt.observed, o.frame = f ∧ o.exit = a.exit) →
        Coverage.Descendant q.entry q.frame j f →
        j.ledger.state.current d.target = q.entry.ledger.state.current d.target →
        run j f = some a → a.pending.ledger.state.current d.target = j.ledger.state.current d.target) :
    Preserves ds d.target permits qs := by
  intro q mem other keep ok j f a here direct rw pass good seen visit same linked child
  have code := direct.trans here
  have img : Installed d.image j f :=
    ⟨direct,by rw [code,linked.1 d member],child.supported⟩
  exact rule q mem other keep ok here img rw pass good seen visit same
    (linked.2 d member code run (fun _ _ _ _ => rfl))

private theorem ranChild {j : State} {f : Frame} {a : Outcome} (exec : Executed j f a) :
    run j f = some a := by
  obtain ⟨fuel,ran⟩ := exec.ran
  rw [run,exec.supported]
  exact (drive_eq j (start j f) (Nat.lt_succ_self _)
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self f.gas) (Nat.le_max_right fuel _))).trans
    (drive_more ran (Nat.le_max_left _ _))

private theorem foreignSlots {q : RecordedCall} {p : Process} {a : Outcome}
    {permits : Frame → Bool} (tree : Watched (Bundle.Applies ds) j p a)
    (verified : Preserves ds owner permits qs)
    (pass : safeVisits owner permits qs = true)
    (mem : q ∈ qs) (other : q.frame.owner ≠ owner)
    (keep : q.keep = true) (ok : q.receipt.exit.success = true)
    (away : p.env.owner ≠ owner)
    (now : p.journal.ledger.state.current owner = q.entry.ledger.state.current owner)
    (scope : a.observed ⊆ q.receipt.observed) (success : a.exit.success = true)
    (reached : ∃ g, Coverage.Descendant q.entry q.frame j g ∧ Coverage.Reached (start j g) p) :
    a.pending.ledger.state.current owner = q.entry.ledger.state.current owner := by
  induction tree with
  | next move _ ih =>
    obtain ⟨g,node,path⟩ := reached
    have step := Gate.localStep move
    exact ih (step.owner ▸ away) ((step.foreign _ away.symm).persistent.trans now) scope success
      ⟨g,node,path.next move⟩
  | halt stop =>
    simp only [close] at success ⊢
    simpa [success] using now
  | @enter j p t a b move ran linked child rest ih ih' =>
    obtain ⟨g,node,path⟩ := reached
    have visit := node.enter path move
    have call := Calls.entered (Gate.localEnter move).1
    have branch : (⟨t.msg.kind,t.child,b.exit,b.gasLeft⟩ :: b.observed) ⊆ q.receipt.observed := by
      obtain ⟨visits,h,_⟩ := rest.observations
      intro o m
      apply scope
      rw [h]
      exact List.mem_append_left _ (List.mem_append_right _ m)
    refine ih' (by change t.suspended.env.owner ≠ owner; rw [call.owner]; exact away) ?_ scope success
      ⟨g,node,path.returned move (ranChild ran)⟩
    change (b.finish t.suspended.journal).ledger.state.current owner = _
    unfold Attempt.finish
    split
    · next good =>
      have entry := (Gate.entry_frozen call (Gate.Intact.refl owner p.journal.ledger).toFrozen).persistent.trans now
      by_cases here : t.child.owner = owner
      · refine Eq.trans ?_ entry
        cases ro : t.child.readOnly with
        | true => rw [(Gate.staticTree child ro rfl rfl).2]
        | false =>
          have seen := branch (List.mem_cons_self ..)
          have allowed := List.all_eq_true.mp pass q mem
          simp only [other, beq_iff_eq, keep, ok, Bool.not_true, Bool.or_false, false_or,
            Bool.or_eq_true] at allowed
          have valid := List.all_eq_true.mp allowed _ seen
          exact verified q mem other keep ok here ((Gate.route call.dispatch away here).trans here.symm)
            ro (by simpa [here,good,ro] using valid) good ⟨_,seen,rfl,rfl⟩ visit entry linked ran
      · exact ih here entry (fun _ m => branch (.tail _ m)) good ⟨_,visit,.start⟩
    · rw [call.touch]
      exact now

theorem safe_stable {permits : Frame → Bool} (seen : ServiceNetwork.Observed ds qs k)
    (pass : safeVisits owner permits qs = true) (verified : Preserves ds owner permits qs) :
    Stable owner qs :=
  fun q mem other keep ok => foreignSlots (seen.2 q mem).2 verified pass mem other keep ok
    other rfl (List.Subset.refl _) ok ⟨_,.root,.start⟩

/-- Reuse a linked pure runtime certificate for ordinary CALLs. -/
theorem pure_stable {d : Bundle.Item} {bill : EVM.Input → EVM.Bill}
    (seen : ServiceNetwork.Observed ds qs k) (member : d ∈ ds)
    (pure : Bundle.Implements d (Bundle.pureRule bill)) : Stable d.target qs := by
  apply safe_stable (permits := fun _ => true) seen (by simp [safeVisits])
  intro _ _ _ _ _ j f a here direct _ _ _ _ _ _ linked _
  have eq := Option.some.inj (linked.2 d member (direct.trans here) _ pure)
  rw [← eq]
  unfold Pure.expected
  split <;> rfl

/-- Static and failed children require no contract-specific premises. -/
theorem static_stable (seen : ServiceNetwork.Observed ds qs k)
    (pass : safeVisits owner (fun _ => false) qs = true) : Stable owner qs :=
  safe_stable seen pass (by intro _ _ _ _ _ _ _ _ _ _ _ no; contradiction)

/-- Prefer the decidable trace test. A state proof is an alternative for
    services with successful cross-root calls in a writable context. -/
def Independent (owner : Address) (qs : List RecordedCall) : Prop :=
  safeVisits owner (fun _ => false) qs = true ∨ Stable owner qs

theorem Independent.stable (h : Independent owner qs)
    (seen : ServiceNetwork.Observed ds qs k) : Stable owner qs :=
  h.elim (static_stable seen) id

theorem quiet_stable (seen : ServiceNetwork.Observed ds qs k)
    (pass : quiet owner qs = true) : Stable owner qs := by
  apply static_stable seen
  simp [safeVisits,quiet] at pass ⊢
  grind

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
      rw [(i.settled j o).2]
      unfold Attempt.finish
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
      ∀ item ∈ items, spec.valid (index item.target) → Independent item.target calls →
        ∃ last, spec.result (index item.target) item (selected item.target calls) last ∧
          finish.ledger.state.current item.target = last.current

theorem audits (shared : Histories roots ds j check) (rules : ∀ item ∈ roots, spec.Rule item) :
    spec.Audits roots ds j check := by
  intro index xs fit
  obtain ⟨calls,finish,ran,order,code,seen,covered,each⟩ := shared _ xs fit
  refine ⟨calls,finish,ran,order,code,seen,fun q mem => (covered q mem).2,?_⟩
  intro item mem ok stable
  obtain ⟨last,record,slots⟩ := each item mem (stable.stable seen)
  exact ⟨last,rules item mem _ ok _ _ (spec.localize index (d := item) record),slots⟩

end Interface

end FormalEVM.IR.Auto.ServiceReplay.ServiceRoots
