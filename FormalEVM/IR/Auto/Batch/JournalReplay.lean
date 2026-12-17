import FormalEVM.IR.Auto.Batch.FixedBooks
import FormalEVM.IR.Auto.Batch.LedgerDomain
import FormalEVM.IR.Auto.Batch.LeafReplay
import FormalEVM.IR.Auto.ServiceVisits

/-! Replay requests independently of claimed replies or child lists. The machine
    and key-domain check has no source semantics. A separate executable audit
    consumes its actual trees, also checking discarded attempts. -/
namespace FormalEVM.IR.Auto.Batch.JournalReplay
open World World.Execution ServiceReplay Proof
attribute [local irreducible] World.Execution.run FrameReplay.run

structure Sample where
  entry : State
  frame : Frame
  receipt : FrameReplay.Run
  keep : Bool
  access : EVM.Deployment.AccessList := []

def Sample.record (q : Sample) : RecordedCall :=
  ⟨q.entry,q.frame,q.receipt.result,q.keep⟩

def play (j : State) : List Request → Option (List Sample × State)
  | [] => some ([],j)
  | i :: tail => do
    if ¬ i.payable j then none else
      let r ← FrameReplay.run (i.credit j) i.frame
      let (qs,k) ← play (i.settle j r.result) tail
      return (⟨i.credit j,i.frame,r,i.keep,i.access⟩ :: qs,k)

theorem play_erase (j : State) (xs : List Request) :
    (play j xs).map (fun p => (p.1.map Sample.record,p.2)) = driveJournal j xs := by
  induction xs generalizing j with
  | nil => rfl
  | cons i xs ih =>
    rw [play, driveJournal, ← FrameReplay.run_result]
    split
    · rfl
    cases FrameReplay.run (i.credit j) i.frame with
    | none => rfl
    | some r =>
      simp only [Option.map,bind,Option.bind,pure,Pure.pure]
      rw [← ih]
      cases play (i.settle j r.result) xs <;> rfl

abbrev Keys := List RecordedCall → Bool

/-- Domain of the journal. No endpoint, transition or expected observation
    is passed to this check. The key predicate sees actual child frames. -/
def accepts (network : List Bundle.Item) (keys : Keys) (qs : List RecordedCall) :=
  ServiceRoots.checkRoots network (fun _ _ => true) qs && keys qs

def ready (network : List Bundle.Item) (keys : Keys) (j : State) (xs : List Request) :=
  (play j xs).any fun p => accepts network keys (p.1.map Sample.record)

def Admitted (network : List Bundle.Item) (keys : Keys) (j : State) (xs : List Request) : Prop :=
    ServiceRoots.Admits network (fun _ _ => True) Coverage.Ordinary j xs ∧
    ∃ qs k, driveJournal j xs = some (qs,k) ∧ keys qs = true ∧
      ∀ q ∈ qs, q.frame.codeAt = q.frame.owner

theorem ready.sound {network keys j xs} (ok : ready network keys j xs = true) :
    Admitted network keys j xs := by
  unfold ready at ok
  cases h : play j xs with
  | none => rw [h] at ok; contradiction
  | some pair =>
    obtain ⟨samples,k⟩ := pair
    simp only [h,Option.any_some,accepts,Bool.and_eq_true] at ok
    have played := (play_erase j xs).symm
    rw [h] at played
    change driveJournal j xs = some (samples.map Sample.record,k) at played
    refine ⟨ServiceRoots.checkRoots.sound (fun _ => trivial) played ok.1,
      _,_,played,ok.2,?_⟩
    intro q mem
    exact eq_of_beq (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.1 q mem)).1).2

/-- Convert only machine data. In particular no expected result or calldata
    for an external call comes from the input. -/
def Sample.tx (q : Sample) : ProjectReplay.Transaction :=
  let f := q.frame
  let o := q.receipt.result
  let limit := f.gas + Request.intrinsic f.data + EVM.Deployment.accessFee q.access
  let gross := limit - o.gasLeft
  let logs := o.pending.ledger.state.logs.drop q.entry.ledger.state.logs.length
  ⟨none,f.sender,f.owner,f.data,limit,gross - EVM.Storage.cappedRefund gross o.pending.ledger.state.refund,
    q.entry.ledger.state.timestamp,o.exit,logs,o.observed.map ProjectReplay.child,q.access,[]⟩

/-- A STATICCALL to an ordinary account without code returns zero bytes.
    Require a single isolated child from the actual execution and a clean
    rejection by the parent. No client method or assumed reply is involved. -/
def noCodeQuery (client : Address) (q : Sample) : Bool := Id.run do
  let [(.staticCall,.frame j g r [] w)] := q.receipt.children | return false
  let f := q.frame
  let o := q.receipt.result
  return g.readOnly && g.value == 0 && g.sender == f.owner &&
    g.owner == g.codeAt && g.owner != client && g.owner != f.owner &&
    !Calls.precompile g.owner && (j.ledger.code g.owner).isEmpty &&
    r.exit == .returned [] && r.observed.isEmpty &&
    w.persistent.isEmpty && w.transient.isEmpty &&
    j.ledger.state.logs == r.pending.ledger.state.logs &&
    o.observed == [⟨.staticCall,g,r.exit,r.gasLeft⟩] && o.exit == .reverted [] &&
    q.receipt.writes.persistent.isEmpty && q.receipt.writes.transient.isEmpty &&
    q.entry.ledger.state.logs == o.pending.ledger.state.logs

/-- A failed lookup on deployed code is distinct from an empty-code reply.
    The independent leaf audit must match the selector against the callee ABI. -/
def deniedQuery (client : Address) (q : Sample) : Bool := Id.run do
  let [(.staticCall,.frame _ g r [] _)] := q.receipt.children | return false
  let o := q.receipt.result
  return g.owner != client && StaticQueries.denied q.frame q.receipt.children &&
    o.observed == [⟨.staticCall,g,r.exit,r.gasLeft⟩] &&
    (o.exit == .reverted [] || (o.exit == .exception &&
      QueryBudget.verified q.entry q.frame o q.receipt.children q.receipt.writes)) &&
    q.receipt.writes.persistent.isEmpty && q.receipt.writes.transient.isEmpty &&
    q.entry.ledger.state.logs == o.pending.ledger.state.logs &&
    q.entry.ledger.state.refund == o.pending.ledger.state.refund

def checkQueries {σ : Type} (routes : List (Nat × DSL.Fixed.Endpoint σ))
    (m : ProjectReplay.Model σ) (client : Address) (s : σ) (q : Sample) : Except String Unit :=
  ProjectReplay.checkTreeViews routes m client s q.tx q.entry q.frame q.receipt

def stepClient {σ : Type} (routes : List (Nat × DSL.Fixed.Endpoint σ))
    (s : σ) (q : Sample) (errors : List DSL.Fixed.ErrorDecl := []) : Except String σ :=
  ProjectReplay.stepTree routes s q.tx q.entry q.frame q.receipt errors

/-- Pre-state of an executed root. This includes attempts whose effects
    were deliberately discarded. These values are computed, never supplied. -/
structure OpeningState (σ : Type) where
  state : σ
  books : LeafReplay.Books
  sample : Sample

/-- In a journal of nonpayable contracts the dispatcher must reject a value
    transfer before reaching any method, even a dynamic writer. An exception
    must be attributed to the failing instruction by the budget checker. -/
def rejectsValue (q : Sample) : Bool :=
  let o := q.receipt.result
  let before := q.entry.ledger.state
  let after := o.pending.ledger.state
  q.frame.value != 0 && q.receipt.children.isEmpty && o.observed.isEmpty &&
    q.receipt.writes.persistent.isEmpty && q.receipt.writes.transient.isEmpty &&
    before.logs == after.logs && before.refund == after.refund &&
    (o.exit == .reverted [] || (o.exit == .exception && o.gasLeft == 0 &&
      LeafBudget.check q.entry q.frame {}))

/-- Audit an arbitrary sequence of fresh or discarded frames. Check client
    views against both DSLs. For other destinations distinguish empty
    accounts from dispatch misses on tracked code. -/
def auditTrace {σ : Type} (m : ProjectReplay.Model σ) (client : Address)
    (initial : σ) (leaves : LeafReplay.Books) (samples : List Sample)
    : Except String ((σ × LeafReplay.Books) × List (OpeningState σ)) := do
  unless DSL.Fixed.ErrorDecl.catalogValid m.errors do throw "invalid DSL error ABI"
  let mut acc := []
  let routes := m.methods.map fun d => (EVM.methodID d.header.canonical,d)
  let mut state := initial
  let mut books := leaves
  for q in samples do
    let f := q.frame
    let o := q.receipt.result
    if f.readOnly || f.owner != f.codeAt then throw "unsupported journal frame"
    if f.value != 0 then
      if (f.owner != client && (books.lookup f.owner).isNone) || !rejectsValue q then
        throw "nonpayable dispatch did not fail cleanly"
      for j in [q.entry,o.pending] do
        ProjectReplay.checkStorage m state (j.ledger.state.current client)
        for (target,i) in books do LeafReplay.storage i (j.ledger.state.current target)
      acc := ⟨state,books,q⟩ :: acc
      continue
    if f.owner != client then
      if (books.lookup f.owner).isSome then
        for (_, .frame _ g _ _ _) in q.receipt.children do
          if (g.owner != client || g.codeAt != client) && !noCodeQuery client q &&
              !((books.lookup g.owner).isSome && deniedQuery client q) then
            throw "query outside client or isolated ABI rejection"
      else if !o.observed.isEmpty then throw "call from untracked peer"
    let before := q.entry.ledger.state.logs
    if o.pending.ledger.state.logs.take before.length != before then throw "prior journal changed"
    let next ← LeafReplay.visit 1025 books
      (.frame q.entry f o q.receipt.children q.receipt.writes)
    ProjectReplay.checkStorage m state (q.entry.ledger.state.current client)
    let after ← if f.owner == client then stepClient routes state q m.errors else do
      checkQueries routes m client state q
      pure state
    ProjectReplay.checkStorage m after (o.pending.ledger.state.current client)
    -- Even discarded attempts are observed, always in their own pre-state.
    acc := ⟨state,books,q⟩ :: acc
    if q.keep then
      state := after
      books := next
  return ((state,books),acc.reverse)

def observeAll {σ α : Type} (steps : List (OpeningState σ))
    (observe : α → σ → LeafReplay.Books → Sample → Except String α) (seed : α) :=
  steps.foldlM (fun a q => observe a q.state q.books q.sample) seed

def auditWith {σ α : Type} (m : ProjectReplay.Model σ) (client : Address)
    (initial : σ) (leaves : LeafReplay.Books) (samples : List Sample)
    (observe : α → σ → LeafReplay.Books → Sample → Except String α) (seed : α) :
    Except String ((σ × LeafReplay.Books) × α) := do
  let (result,steps) ← auditTrace m client initial leaves samples
  return (result,← observeAll steps observe seed)

def audit {σ : Type} (m : ProjectReplay.Model σ) (client : Address)
    (initial : σ) (leaves : LeafReplay.Books) (samples : List Sample) :
    Except String (σ × LeafReplay.Books) :=
  (auditTrace m client initial leaves samples).map Prod.fst

def visits (qs : List RecordedCall) :=
  qs.flatMap fun q => q.frame :: q.receipt.observed.map (·.frame)

/-- Separation from actual visits, including suppressed receipts. -/
def ledgerKeys (providers : List Address) (coins : List ProjectReplay.Book) : Keys := fun qs =>
  (providers.all fun a => Leaf.Ledger.separated (Leaf.Ledger.collect a (visits qs))) &&
    coins.all fun b => TokenPeers.separate (TokenPeers.cells b.token b.creator [] qs)

structure Deployment where
  entry : State
  network : List Bundle.Item
  creates : List ProjectReplay.Transaction
  client : ProjectReplay.Transaction

/-- Only constructor receipts up to and including the client are consumed. -/
def deploy (images : ProjectReplay.Images) (txs : List ProjectReplay.Transaction)
    (roots : List ProjectReplay.Root) : Option Deployment := do
  let (init,rt) :: _ := images | none
  if !ProjectReplay.creationPrefix txs then none else
    let d ← ProjectReplay.locate images txs
    let creates := txs.takeWhile (·.deploy != some 0) ++ [d.tx]
    let .created code post fee := Creation.run (init ++ d.tx.input) d.request | none
    let j := Creation.activate d.request.addr code post d.peers {}
    if rt != code || roots.any (fun r => j.ledger.code r.addr != r.code) then none else
      let item := ProjectReplay.client d init code post fee
      return ⟨j,item :: roots.map (ProjectReplay.peer j),creates,d.tx⟩

def admits (d : Option Deployment) (keys : Keys) (xs : List Request) :=
  d.any fun a => ready a.network keys a.entry xs

def Eligible (d : Option Deployment) (keys : Keys) (xs : List Request) : Prop :=
  ∃ a, d = some a ∧ Admitted a.network keys a.entry xs

theorem admits.sound {d keys xs} (ok : admits d keys xs = true) : Eligible d keys xs := by
  cases d with
  | none => contradiction
  | some a => exact ⟨a,rfl,ready.sound ok⟩

/-- Initialize the client and all monitored peers from their actual creations. -/
def initializeBooks {σ : Type} (m : ProjectReplay.Model σ)
    (models : List ProjectReplay.Transaction → List LeafReplay.Model)
    (a : Deployment) (samples : List Sample) : Except String (σ × LeafReplay.Books) := do
  let peers := models (a.creates ++ samples.map Sample.tx)
  let mut books := []
  for t in a.creates.dropLast do
    books ← LeafReplay.inspect peers t a.entry none books
  if let some reason := LeafReplay.missing peers books then throw reason
  let args := decode (m.ctor.inputs.flatMap DSL.Fixed.Field.layout).length a.client.input
  let .done s := m.ctor.init (ProjectReplay.context a.client) args | throw "client init failed"
  ProjectReplay.checkStorage m s (a.entry.ledger.state.current a.client.target)
  return (s,books)

/-- Constructor and call semantics are checked separately from admission.
    Model builders discover their slots from the actual entered frames. -/
def checkedTrace {σ : Type} (m : ProjectReplay.Model σ)
    (models : List ProjectReplay.Transaction → List LeafReplay.Model)
    (a : Deployment) (samples : List Sample) : Except String (List (OpeningState σ)) := do
  let (s,books) ← initializeBooks m models a samples
  return (← auditTrace m a.client.target s books samples).2

def auditSamples {σ : Type} (m : ProjectReplay.Model σ)
    (models : List ProjectReplay.Transaction → List LeafReplay.Model)
    (a : Deployment) (samples : List Sample) : Option String :=
  match checkedTrace m models a samples with
  | .error reason => some reason
  | .ok _ => none

def divergence {σ : Type} (m : ProjectReplay.Model σ)
    (models : List ProjectReplay.Transaction → List LeafReplay.Model)
    (d : Option Deployment) (xs : List ServiceReplay.Request) : Option String := do
  let some a := d | return "invalid deployment"
  let some (samples,_) := play a.entry xs | return "unsupported journal"
  auditSamples m models a samples

def call (sender target : Address) (data : Bytes) (gas : Nat) (now : Fin EVM.modulus)
    (keep : Bool) : Request := {
  frame := ⟨target,target,sender,0,data,gas,false⟩
  opening := some {timestamp := now,warm := fun a => a == sender || a == target || Calls.precompile a}
  keep }

def inputs (txs : List ProjectReplay.Transaction) : List Request :=
  txs.map fun t => {toInvocation := ProjectReplay.setup t, access := t.access}

open ProjectReplay DSL.Fixed Timed

/-- Universal consequence of admission for the *same* request list, journal,
    deployment and final state. No LP audit or client DSL output is assumed. -/
def Linked {σ : Type} (init rt : Bytes) (plan : Timed.Plan) (ctor : Constructor σ)
    (encode : σ → List Nat) (inv : σ → Prop) (router : Bucket.Plan) (ds : List (Endpoint σ))
    (groups : List (IR.Auto.Coverage.Group σ)) (pre : σ → EVM.Storage.State → Prop)
    (peers : Images) (txs : List Transaction) (roots : List Root)
    (providers : List Address) (books : List Book) : Prop :=
  let c := FixedNetwork.checks (FixedNetwork.spec init plan ctor encode inv router ds groups pre)
    trivial (fun _ _ => trivial)
  ∀ xs, Eligible (deploy ((init,rt)::peers) txs roots) (ledgerKeys providers books) xs →
    ∃ a qs k item, deploy ((init,rt)::peers) txs roots = some a ∧
      a.network = item :: roots.map (peer a.entry) ∧ driveJournal a.entry xs = some (qs,k) ∧
      c.Projected [item] a.network a.entry xs qs k ∧
      ∀ b ∈ books, TokenPeers.Accounted b.token b.creator a.entry qs k

theorem linked {σ : Type} {init rt : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
    {encode : σ → List Nat} {inv : σ → Prop} {router : Bucket.Plan} {ds : List (Endpoint σ)}
    {groups : List (IR.Auto.Coverage.Group σ)} {pre : σ → EVM.Storage.State → Prop}
    {peers : Images} {txs : List Transaction} {roots : List Root} {providers : List Address}
    {books : List Book}
    (network : NetworkFromActivation init rt plan ctor encode inv router ds groups pre peers txs roots)
    (origins : BooksFromActivation init rt peers txs books) :
    Linked init rt plan ctor encode inv router ds groups pre peers txs roots providers books := by
  obtain ⟨d,s,fee,found,created,all⟩ := network
  intro xs fit
  obtain ⟨a,deployed,admit,qs,k,played,separated,direct⟩ := fit
  have installed := deployed
  simp only [deploy,bind,Option.bind,pure,Pure.pure,found,created] at deployed
  split at deployed <;> try contradiction
  split at deployed <;> try contradiction
  cases Option.some.inj deployed
  obtain ⟨rs,last,run,_,_,_,projected⟩ := (all {}).2 xs admit
  cases Option.some.inj (played.symm.trans run)
  refine ⟨_,_,_,_,installed,rfl,played,projected,?_⟩
  intro b hb
  apply (origins _ found s {}).2 xs qs k played direct b hb
  exact TokenPeers.separate.sound (List.all_eq_true.mp (Bool.and_eq_true_iff.mp separated).2 b hb)

abbrev Catalogs := Leaf.Ledger.Domain → Leaf.Catalog Unit

/-- The keys are derived from the *whole* journal. Never filter a callback
    and then present the rest as a continuous history for a local catalog. -/
def Catalogued (d : Option Deployment) (token : Address) (books : List Book)
    (catalog : Catalogs) (initial : DSL.State) : Prop :=
  ∀ xs, Eligible d (ledgerKeys [token] books) xs →
    ∃ a qs k, ∃ dom : Leaf.Ledger.Domain, d = some a ∧ driveJournal a.entry xs = some (qs,k) ∧
      dom.keys = Leaf.Ledger.collect token (visits qs) ∧
      ((catalog dom).covers token (visits qs) = true →
        ServiceReplay.Linked ((catalog dom).peer token ()) initial qs k)

/-- Initial readiness is independent of the choice of methods for the journal. -/
theorem readyPeer {init rt : Bytes} {peers : Images} {txs : List Transaction}
    {roots : List Root} {token : Address} {c : Leaf.Catalog Unit} {initial : DSL.State}
    {a : Deployment} (start : installed init rt peers txs token c = true ∧
      Initialized init rt peers txs roots token c [] () initial)
    (deployed : deploy ((init,rt)::peers) txs roots = some a) :
    (c.peer token ()).ready a.entry initial := by
  obtain ⟨image,d,s,fee,head,mid,found,created,first,repr,_⟩ := start
  simp only [installed,found,Option.any_some,decide_eq_true_eq] at image
  cases Option.some.inj (show some ([],Creation.activate d.request.addr rt s d.peers {}) = _ from first)
  simp only [deploy,bind,Option.bind,pure,Pure.pure,found,created] at deployed
  split at deployed <;> try contradiction
  split at deployed <;> try contradiction
  cases Option.some.inj deployed
  exact ⟨image.2.1,(Creation.others image.1).1.trans image.2.2,repr⟩

theorem catalogued {init rt : Bytes} {peers : Images} {txs : List Transaction}
    {roots : List Root} {token : Address} {books : List Book} {catalog : Catalogs} {initial : DSL.State}
    (start : ∀ d, installed init rt peers txs token (catalog d) = true ∧
      Initialized init rt peers txs roots token (catalog d) [] () initial) :
    Catalogued (deploy ((init,rt)::peers) txs roots) token books catalog initial := by
  intro xs fit
  obtain ⟨a,deployed,_,qs,k,played,separated,direct⟩ := fit
  let dom : Leaf.Ledger.Domain := ⟨Leaf.Ledger.collect token (visits qs),
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp separated).1 token (.head _)⟩
  refine ⟨_,_,_,dom,deployed,played,rfl,?_⟩
  intro covered
  have visit (f : Frame) (mem : f ∈ visits qs) :=
    of_decide_eq_true (List.all_eq_true.mp covered f mem)
  refine ServiceReplay.link _ (readyPeer (start dom) deployed) played ?_ ?_
  · exact fun q mem own =>
      ⟨(direct q mem).trans own, visit _ (List.mem_flatMap.mpr ⟨q,mem,.head _⟩) own⟩
  · exact fun q mem o reached =>
      visit _ (List.mem_flatMap.mpr ⟨q,mem,.tail _ (List.mem_map.mpr ⟨o,reached,rfl⟩)⟩)

/-- Selected journal is covered by the local catalog exactly when no
    excluded selector actually ran, including discarded and nested visits. -/
def classifiedAt (entry : State) (xs : List ServiceReplay.Request) (token : Address) (catalog : Catalogs)
    (excluded : Nat) (count : Nat) : Bool :=
  (driveJournal entry xs).any fun p =>
    let fs := visits p.1
    let keys := Leaf.Ledger.collect token fs
    if h : Leaf.Ledger.separated keys = true then
      let c := catalog ⟨keys,h⟩
      let (special,ordinary) := fs.partition fun f => f.owner == token && EVM.read 4 f.data == excluded
      special.length == count && c.covers token ordinary && (c.covers token fs == (count == 0))
    else false

def classify (d : Option Deployment) (xs : List ServiceReplay.Request) (token : Address) (catalog : Catalogs)
    (excluded count : Nat) : Bool :=
  d.any fun a => classifiedAt a.entry xs token catalog excluded count

/-- For an all-local request list, discharge the catalog coverage condition.
    With a query present, preserve only the classification, never a leaf claim. -/
def Classified (d : Option Deployment) (xs : List ServiceReplay.Request) (token : Address)
    (catalog : Catalogs) (initial : DSL.State) (excluded count : Nat) : Prop :=
  classify d xs token catalog excluded count = true ∧
  (count = 0 → ∃ a qs k, ∃ dom : Leaf.Ledger.Domain,
    d = some a ∧ driveJournal a.entry xs = some (qs,k) ∧
    dom.keys = Leaf.Ledger.collect token (visits qs) ∧
    ServiceReplay.Linked ((catalog dom).peer token ()) initial qs k)

theorem Catalogued.classified {d token books catalog initial xs excluded count}
    (cert : Catalogued d token books catalog initial)
    (input : Eligible d (ledgerKeys [token] books) xs)
    (checked : classify d xs token catalog excluded count = true) :
    Classified d xs token catalog initial excluded count := by
  refine ⟨checked,?_⟩
  rintro rfl
  obtain ⟨a,qs,k,⟨_,ok⟩,rfl,ran,rfl,link⟩ := cert _ input
  refine ⟨_,_,_,_,rfl,ran,rfl,link ?_⟩
  simp only [classify,classifiedAt,Option.any_some,ran,ok,↓reduceDIte,Bool.and_eq_true,beq_self_eq_true,
    beq_iff_eq] at checked
  exact checked.2

end FormalEVM.IR.Auto.Batch.JournalReplay
