import FormalEVM.IR.Auto.Batch.JournalReplay
import FormalEVM.IR.Auto.TextExecution
import FormalEVM.IR.Auto.Rollback

/-! Compose a verified root writer that can query another service with all the
    ordinary direct and nested visits to a catalog. The same model and key
    domain cover the entire journal, even across discarded transactions. -/
namespace FormalEVM.IR.Auto.Batch.JournalReplay
open World World.Execution ServiceReplay Proof
attribute [local irreducible] World.Execution.run project
set_option maxHeartbeats 650000

/-- A miss may run out of gas before reaching the dispatch revert. Require
    the actual failing instruction to make progress on a local gas top-up,
    with no intervening child or write. -/
def dispatchMiss (q : RecordedCall) : Bool :=
  q.receipt.observed.isEmpty && (q.receipt.exit == .reverted [] ||
    (q.receipt.exit == .exception && q.receipt.gasLeft == 0 &&
      LeafBudget.check q.entry q.frame {}))

def DispatchFailure (q : RecordedCall) : Prop :=
  q.receipt.exit = .reverted [] ∨
    (q.receipt.exit = .exception ∧ q.receipt.gasLeft = 0 ∧
      FrameReplay.run q.entry q.frame = some ⟨⟨q.entry,.exception,0,[]⟩,[],{}⟩ ∧
      LeafBudget.Exhausted (start q.entry q.frame))

theorem dispatchMiss.sound {q : RecordedCall} (pass : dispatchMiss q = true) :
    DispatchFailure q ∧ q.receipt.exit.success = false ∧ q.receipt.observed = [] := by
  simp only [dispatchMiss,Bool.and_eq_true,Bool.or_eq_true,List.isEmpty_iff,beq_iff_eq] at pass
  rcases pass with ⟨quiet,rev | ⟨⟨ex,z⟩,gas⟩⟩
  · exact ⟨.inl rev,by rw [rev]; rfl,quiet⟩
  · exact ⟨.inr ⟨ex,z,(LeafBudget.check_sound gas).2⟩,by rw [ex]; rfl,quiet⟩

/-- The only permitted self entry is a single failed read-only child.
    There can be no intervening query and the parent must roll back. -/
def isolatedWriter (token : Address) (q : RecordedCall) : Bool := Id.run do
  if q.receipt.observed.all (fun b => b.frame.owner != token) then return true
  let [b] := q.receipt.observed | return false
  let g := b.frame
  return b.kind == .staticCall && g.owner == token && g.codeAt == token &&
    g.sender == token && g.readOnly && g.value == 0 &&
    (b.exit == .reverted [] || (b.exit == .exception && b.gasLeft == 0)) &&
    !q.receipt.exit.success

/-- A writer inside a foreign root remains out of scope. -/
def coversWriter (c : Leaf.Catalog Unit) (token : Address)
    (accepts : EVM.Input → Prop) [∀ i, Decidable (accepts i)] (qs : List RecordedCall) :=
  qs.all fun q =>
    if q.frame.owner = token ∧ accepts (Pure.input q.frame) then
      isolatedWriter token q
    else if q.frame.owner = token ∧ ¬ c.admits q.frame = true then
      dispatchMiss q
    else c.covers token (visits [q])

variable {scope : Type} (p : Dynamic.TextSource scope)

/-- Successful returns use both ABI-decoded slices and the original DSL write.
    A failed frame is a rollback, not a claim about a particular error reason. -/
def TextStep (q : RecordedCall) (s t : DSL.State) : Prop :=
  if q.receipt.exit.success then
    ∃ a b : Dynamic.Slice,
      Dynamic.Field.get ⟨0,p.left⟩ (q.frame.data.drop 4) = some a ∧
      Dynamic.Field.get ⟨32,p.right⟩ (q.frame.data.drop 4) = some b ∧
      q.frame.readOnly = false ∧ q.receipt.exit = .returned [] ∧
      q.receipt.pending.ledger.state.logs = q.entry.ledger.state.logs ∧
      p.program.write p.action.method.name
        [.text (a.bytes (q.frame.data.drop 4)),.text (b.bytes (q.frame.data.drop 4))]
        {sender := q.frame.sender.val,read := s} [.returned q.frame.sender.val]
        ⟨.success 0,[.call (p.target s) p.owner [] .abi .closed (.returned q.frame.sender.val)]⟩ t
  else q.receipt.pending = q.entry ∧ t = s

inductive WithWriter (l : LeafSpec DSL.State) (accepts : EVM.Input → Prop) :
    DSL.State → List RecordedCall → DSL.State → Prop
  | nil {s} : WithWriter l accepts s [] s
  | localStep {q qs s u t}
      (step : Sequence l s [q] u)
      (tree : Watched l.inspect q.entry (start q.entry q.frame) q.receipt)
      (tail : WithWriter l accepts u qs t) : WithWriter l accepts s (q :: qs) t
  | rejected {q : RecordedCall} {qs s t}
      (own : q.frame.owner = l.target) (image : q.frame.codeAt = l.target)
      (outside : ¬ accepts (Pure.input q.frame)) (absent : ¬ l.accepts q.frame)
      (entry : l.ready q.entry s) (reason : DispatchFailure q)
      (quiet : q.receipt.observed = []) (restored : q.receipt.pending = q.entry)
      (tail : WithWriter l accepts s qs t) : WithWriter l accepts s (q :: qs) t
  | writer {q : RecordedCall} {qs s u t}
      (own : q.frame.owner = l.target) (image : q.frame.codeAt = l.target)
      (admitted : accepts (Pure.input q.frame))
      (isolated : isolatedWriter l.target q = true)
      (entry : l.ready q.entry s) (step : TextStep p q s u) (pending : l.ready q.receipt.pending u)
      (tail : WithWriter l accepts (if q.keep && q.receipt.exit.success then u else s) qs t) :
      WithWriter l accepts s (q :: qs) t

variable {p} {accepts : EVM.Input → Prop} [∀ i, Decidable (accepts i)]
  {c : Leaf.Catalog Unit} {token : Address} {j k : State} {s : DSL.State}
  {xs : List Request} {qs : List RecordedCall}

omit [∀ i, Decidable (accepts i)] in
theorem writeStep (live : scope)
    (repr : ∀ a st, c.profile.repr () a st ↔ p.valid a ∧ p.rep live st a)
    (cert : p.Success c.profile.code accepts) {f : Frame} {o : Outcome} (keep : Bool)
    (entry : (c.peer token ()).ready j s)
    (own : f.owner = token) (code : f.codeAt = token)
    (admit : accepts (Pure.input f)) (ran : World.Execution.run j f = some o) :
    ∃ u, TextStep p ⟨j,f,o,keep⟩ s u ∧ (c.peer token ()).ready o.pending u := by
  unfold TextStep
  dsimp only
  split
  next ok =>
    obtain ⟨valid,rep⟩ := (repr s _).mp entry.2.2
    obtain ⟨a,b,u,left,right,mutable,ret,logs,safe,mem,applied⟩ :=
      cert live s j f o valid (own ▸ rep) (code ▸ entry.1) (code ▸ entry.2.1) admit ran ok
    have images := (watchRun (protect := Executed) (fun _ h => h) rfl ran).2.2
    exact ⟨u,⟨a,b,left,right,mutable,ret,logs,applied⟩,entry.1,
      (congrFun images token).trans entry.2.1,(repr u _).mpr ⟨safe,own ▸ mem⟩⟩
  next failed =>
    have same := (Rollback.ofRun ran (Bool.eq_false_iff.mpr failed)).pending
    exact ⟨s,⟨same,rfl⟩,same.symm ▸ entry⟩

theorem joinWriter (live : scope)
    (repr : ∀ a st, c.profile.repr () a st ↔ p.valid a ∧ p.rep live st a)
    (cert : p.Success c.profile.code accepts)
    (initial : (c.peer token ()).ready j s)
    (played : driveJournal j xs = some (qs,k))
    (direct : ∀ q ∈ qs, q.frame.codeAt = q.frame.owner)
    (covered : coversWriter c token accepts qs = true) :
    ∃ t, WithWriter p (c.peer token ()) accepts s qs t ∧ (c.peer token ()).ready k t := by
  induction xs generalizing j qs s with
  | nil =>
    cases Option.some.inj played
    exact ⟨s,.nil,initial⟩
  | cons i rest ih =>
    rw [driveJournal] at played
    split at played
    · contradiction
    rename_i funds
    obtain ⟨o,ran,more⟩ := Option.bind_eq_some_iff.mp played
    obtain ⟨⟨rs,z⟩,tail,eq⟩ := Option.bind_eq_some_iff.mp more
    cases Option.some.inj eq
    have head := List.all_eq_true.mp covered _ (.head _)
    have next := fun {u} (h : (c.peer token ()).ready (i.settle j o) u) =>
      ih h tail (fun q mem => direct q (.tail _ mem))
        (List.all_eq_true.mpr (fun q mem => List.all_eq_true.mp covered q (.tail _ mem)))
    let l := c.peer token ()
    have entry := l.transport initial (congrFun (i.images j) _) (congrFun (i.slots j) _)
    have opened := l.transport initial (congrFun (i.opened j).1 _) (congrFun (i.opened j).2 _)
    split at head
    next test =>
      have code := (direct _ (.head _)).trans test.1
      obtain ⟨u,post,pending⟩ := writeStep live repr cert i.keep entry test.1 code test.2 ran
      obtain ⟨t,seq,last⟩ := next (i.leafReady j o (l := l) opened pending)
      exact ⟨t,.writer test.1 code test.2 head entry post pending seq,last⟩
    next outside =>
      split at head
      next missing =>
        obtain ⟨reason,failed,quiet⟩ := dispatchMiss.sound head
        have same := (Rollback.ofRun ran failed).pending
        have ready := i.leafReady j o (l := l) opened (u := s) (same.symm ▸ entry)
        rw [ite_self] at ready
        obtain ⟨t,seq,last⟩ := next ready
        exact ⟨t,.rejected missing.1 ((direct _ (.head _)).trans missing.1)
          (fun h => outside ⟨missing.1,h⟩) missing.2 entry reason quiet same seq,last⟩
      have one : driveJournal j [i] = some ([i.record j o],i.settle j o) := by
        simp only [driveJournal, funds,ite_false,ran,bind,Option.bind,pure,Pure.pure]
      have visit (f : Frame) (mem : f ∈ visits [i.record j o]) :=
        of_decide_eq_true (List.all_eq_true.mp head f mem)
      obtain ⟨watch,u,seq,settled⟩ := ServiceReplay.link (c.peer token ()) initial one
        (by
          intro q mem own
          obtain rfl := List.mem_singleton.mp mem
          exact ⟨(direct _ (.head _)).trans own,visit _ (List.mem_flatMap.mpr ⟨_,.head _,.head _⟩) own⟩)
        (by
          intro q mem b hit
          obtain rfl := List.mem_singleton.mp mem
          exact visit _ (List.mem_flatMap.mpr ⟨_,.head _,.tail _ (List.mem_map.mpr ⟨b,hit,rfl⟩)⟩))
      obtain ⟨t,more,last⟩ := next settled
      exact ⟨t,.localStep seq (watch _ (.head _)) more,last⟩

open ProjectReplay

def Written (c : Leaf.Catalog Unit) (token : Address) (initial : DSL.State)
    (p : Dynamic.TextSource scope) (accepts : EVM.Input → Prop) (qs : List RecordedCall) (k : State) : Prop :=
  c.profile.spec = p.program.runtime ∧
    ∃ t, WithWriter p (c.peer token ()) accepts initial qs t ∧ (c.peer token ()).ready k t

def Writable (d : Option Deployment) (token : Address) (books : List Book)
    (catalog : Catalogs) (initial : DSL.State) (p : Dynamic.TextSource scope)
    (accepts : EVM.Input → Prop) [∀ i, Decidable (accepts i)] : Prop :=
  ∀ xs, Eligible d (ledgerKeys [token] books) xs →
    ∃ a qs k, ∃ dom : Leaf.Ledger.Domain, d = some a ∧ driveJournal a.entry xs = some (qs,k) ∧
      dom.keys = Leaf.Ledger.collect token (visits qs) ∧
      (coversWriter (catalog dom) token accepts qs = true →
        Written (catalog dom) token initial p accepts qs k)

theorem writable {init rt : Bytes} {peers : Images} {txs : List Transaction}
    {roots : List Root} {books : List Book} {catalog : Catalogs} {initial : DSL.State}
    (live : Leaf.Ledger.Domain → scope)
    (source : ∀ d, (catalog d).profile.spec = p.program.runtime)
    (repr : ∀ d a st, (catalog d).profile.repr () a st ↔ p.valid a ∧ p.rep (live d) st a)
    (cert : ∀ d, p.Success (catalog d).profile.code accepts)
    (start : ∀ d, installed init rt peers txs token (catalog d) = true ∧
      Initialized init rt peers txs roots token (catalog d) [] () initial) :
    Writable (deploy ((init,rt)::peers) txs roots) token books catalog initial p accepts := by
  intro xs fit
  obtain ⟨a,deployed,_,qs,k,played,separated,direct⟩ := fit
  let dom : Leaf.Ledger.Domain := ⟨Leaf.Ledger.collect token (visits qs),
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp separated).1 token (.head _)⟩
  exact ⟨_,_,_,dom,deployed,played,rfl,fun covered => ⟨source dom,
    joinWriter (live dom) (repr dom) (cert dom) (readyPeer (start dom) deployed)
      played direct covered⟩⟩

def checkWriter (d : Option Deployment) (xs : List Request) (token : Address) (catalog : Catalogs)
    (accepts : EVM.Input → Prop) [∀ i, Decidable (accepts i)] : Bool :=
  d.any fun a => (driveJournal a.entry xs).any fun r =>
    let keys := Leaf.Ledger.collect token (visits r.1)
    if h : Leaf.Ledger.separated keys = true then
      coversWriter (catalog ⟨keys,h⟩) token accepts r.1
    else false

def SelectedWriter (d : Option Deployment) (xs : List Request) (token : Address)
    (catalog : Catalogs) (initial : DSL.State) (p : Dynamic.TextSource scope)
    (accepts : EVM.Input → Prop) [∀ i, Decidable (accepts i)] : Prop :=
  ∃ a qs k, ∃ dom : Leaf.Ledger.Domain, d = some a ∧ driveJournal a.entry xs = some (qs,k) ∧
    dom.keys = Leaf.Ledger.collect token (visits qs) ∧
    coversWriter (catalog dom) token accepts qs = true ∧ Written (catalog dom) token initial p accepts qs k

theorem Writable.selected {d books catalog initial}
    (cert : Writable d token books catalog initial p accepts)
    (input : Eligible d (ledgerKeys [token] books) xs)
    (checked : checkWriter d xs token catalog accepts = true) :
    SelectedWriter d xs token catalog initial p accepts := by
  obtain ⟨a,qs,k,⟨_,ok⟩,rfl,ran,rfl,link⟩ := cert _ input
  simp only [checkWriter,Option.any_some,ran,ok,↓reduceDIte] at checked
  exact ⟨_,_,_,_,rfl,ran,rfl,checked,link checked⟩

end FormalEVM.IR.Auto.Batch.JournalReplay
