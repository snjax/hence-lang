import FormalEVM.IR.Auto.Batch.RoleTokens
import FormalEVM.World.GateFrame

/-!
Replay a whole series of Fixed invocations against one initial token book.
The scope includes reads in later transactions. A successful inner transfer
remains visible to subsequent children of a reverting frame, but the next
invocation sees the book from before that frame.
-/
namespace FormalEVM.IR.Auto.FrameProof.Remote
open World.Execution

/-- Local execution preserves other owners’ storage and transient gates.
This covers successful methods with no calls and unsuccessful call attempts
that did not enter a child. -/
private theorem quiet {j : State} {p : Process} {o : Outcome}
    (tree : Watched (fun _ _ _ => False) j p o)
    (prior : Between p.env.owner j p.journal) : Between p.env.owner j o.pending := by
  induction tree with
  | next move _ ih =>
    have step := Gate.localStep move
    rw [← step.owner]
    apply ih
    rw [step.owner]
    exact prior.trans ⟨fun a ne => (step.foreign a ne).persistent,
      fun a ne => congrFun (step.foreign a ne).transient 0⟩
  | halt stop =>
    simp only [close]
    split
    · exact prior
    · exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  | enter _ _ impossible => contradiction

theorem Between.unobserved {j : State} {f : World.Frame} {o : Outcome}
    (ran : run j f = some o) (empty : o.observed = []) : Between f.owner j o.pending := by
  have tree := (watchRun (protect := Executed) (fun _ h => h) rfl ran).2.1
  exact quiet (Gate.noCalls tree empty) ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem Off.unobserved {j : State} {f : World.Frame} {o : Outcome}
    (ran : run j f = some o) (empty : o.observed = []) : Off f.owner j o.pending :=
  (Between.unobserved ran empty).storage

theorem Off.opening (caller : World.Address) (j : State) (i : Invocation) :
    Off caller j (i.enter j) := by
  unfold Invocation.enter
  split <;> exact fun _ _ => rfl

end FormalEVM.IR.Auto.FrameProof.Remote

namespace FormalEVM.IR.Auto.Batch.Timed
open EVM World.Execution DSL.Fixed Coverage FrameProof
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace Calls

/-- The index of each inner list is the position of the direct parent
invocation in the series, including frames with no external children. -/
inductive Timeline (P : Remote.EffectLaw) (caller : World.Address) :
    List Invocation → State → List Outcome → State → List (List Visit) → Prop
  | nil {j : State} : Timeline P caller [] j [] j []
  | cons {i : Invocation} {rest j o receipts final vs chunks}
      (direct : Direct caller i.frame)
      (ran : World.Execution.run (i.enter j) i.frame = some o)
      (visits : Scan P (i.enter j).ledger.code caller o (i.enter j) [] vs)
      (rollback : o.exit.success = false → o.pending = i.enter j)
      (tail : Timeline P caller rest o.pending receipts final chunks) :
      Timeline P caller (i :: rest) j (o :: receipts) final (vs :: chunks)

abbrev Sessions := Timeline readOrToken

/-- Apply the book of tentative token changes exactly on parent success. -/
def settle {β : Type} (o : Outcome) (before tentative : β) : β :=
  if o.exit.success then tentative else before

inductive StatementsBy {β : Type} (ready : State → β → Prop) (effect : Visit → β → β → Prop) :
    List Outcome → List (List Visit) → β → β → Prop
  | nil {b} : StatementsBy ready effect [] [] b b
  | cons {o receipts vs chunks b tentative last}
      (within : ReplayBy ready effect vs b tentative)
      (post : ready o.pending (settle o b tentative))
      (tail : StatementsBy ready effect receipts chunks (settle o b tentative) last) :
      StatementsBy ready effect (o :: receipts) (vs :: chunks) b last

abbrev Statements (peers : Peers) (keys : Keys) (caller : World.Address) :=
  StatementsBy (Aligned peers keys caller) (Change keys)

variable {caller : World.Address} {j final : State} {calls : List Invocation}
    {receipts : List Outcome} {chunks : List (List Visit)} {vs : List Visit}
    {peers : Peers} {keys : Keys} {book : Books} {o : Outcome}

theorem Scan.empty {P : Remote.EffectLaw} {images : Remote.Images} {front : List Observation}
    (path : Scan P images caller o j front vs) (empty : o.observed = []) :
    front = [] ∧ vs = [] := by
  induction path with
  | done => exact ⟨empty,rfl⟩
  | step _ _ _ _ _ _ ih =>
    have impossible := ih.1
    simp [Remote.segment] at impossible

/-- The parent may fail after successful external operations. Its settled book
is threaded across all subsequent frames, including empty transactions. -/
theorem Timeline.replayBy {β : Type} {book : β} {P images} {ready : State → β → Prop} {effect includeVisit}
    (history : Timeline P caller calls j receipts final chunks)
    (rules : BookRules P caller images ready effect includeVisit)
    (start : ready j book) (code : j.ledger.code = images)
    (used : ∀ vs ∈ chunks, ∀ v ∈ vs, includeVisit v) :
    ∃ last, StatementsBy ready effect receipts chunks book last ∧ ready final last := by
  induction history generalizing book with
  | nil => exact ⟨book,.nil,start⟩
  | @cons i rest j o outs final vs chunks direct ran visits rollback _ ih =>
    have entry := rules.reframe start (Remote.Off.opening _ _ i) (by
      intro x _ zero
      unfold Invocation.enter
      split <;> first | exact zero | rfl)
    have entered : (i.enter j).ledger.code = images := by
      unfold Invocation.enter
      split <;> exact code
    rw [entered] at visits
    obtain ⟨tentative,within,commit⟩ := visits.replayBy rules entry (used _ List.mem_cons_self)
    have post : ready o.pending (settle o book tentative) := by
      unfold settle
      cases succ : o.exit.success with
      | false => rw [rollback succ]; exact entry
      | true =>
        by_cases empty : o.observed = []
        · have localOnly := Remote.Between.unobserved ran empty
          rw [direct.2] at localOnly
          cases (visits.empty empty).2
          cases within
          exact rules.reframe entry localOnly.storage localOnly.free
        · exact commit empty succ
    have stable := (watchRun (protect := Executed) (fun _ h => h) entered ran).2.2
    obtain ⟨last,further,aligned⟩ := ih post stable (fun ws h => used ws (List.mem_cons_of_mem _ h))
    exact ⟨last,.cons within post further,aligned⟩

theorem Enough.chunk (used : Enough peers keys caller (chunks.flatMap tokenCalls))
    (vs : List Visit) (h : vs ∈ chunks) (v : Visit) (mem : v ∈ vs) :
    Enough peers keys caller (tokenCalls [v]) :=
  Enough.single (vs := vs) (fun r hr => used r (List.mem_flatMap.mpr ⟨vs,h,hr⟩)) v mem

theorem Sessions.replay (history : Sessions caller calls j receipts final chunks)
    (start : Aligned peers keys caller j book)
    (used : Enough peers keys caller (chunks.flatMap tokenCalls)) :
    ∃ last, Statements peers keys caller receipts chunks book last ∧
      Aligned peers keys caller final last :=
  history.replayBy tokenRules start rfl used.chunk

variable {last : Books}

theorem Statements.first (h : Statements peers keys caller (o :: receipts) (vs :: chunks) book last) :
    ∃ tentative, Replay peers keys caller vs book tentative ∧
      Aligned peers keys caller o.pending (settle o book tentative) ∧
      Statements peers keys caller receipts chunks (settle o book tentative) last := by
  cases h with
  | cons within post tail => exact ⟨_,within,post,tail⟩

theorem Statements.reverted (h : Statements peers keys caller (o :: receipts) (vs :: chunks) book last)
    (failed : o.exit.success = false) :
    (∃ tentative, Replay peers keys caller vs book tentative) ∧
      Aligned peers keys caller o.pending book ∧ Statements peers keys caller receipts chunks book last := by
  obtain ⟨tentative,replay,post,tail⟩ := h.first
  simp only [settle,failed,Bool.false_eq_true,↓reduceIte] at post tail
  exact ⟨⟨_,replay⟩,post,tail⟩

theorem Statements.committed (h : Statements peers keys caller (o :: receipts) (vs :: chunks) book last)
    (ok : o.exit.success = true) :
    ∃ next, Replay peers keys caller vs book next ∧
      Aligned peers keys caller o.pending next ∧ Statements peers keys caller receipts chunks next last := by
  simpa only [settle,ok,↓reduceIte] using h.first

end Calls

variable {σ : Type} {init rt : Bytes} {plan : Plan} {ctor : Constructor σ}
    {encode targets : σ → List Nat} {inv : σ → Prop} {router : Bucket.Plan}
    {events : List Event} {ds : List (Endpoint σ)} {groups : List (Group σ)}
    {ready : σ → Storage.State → Prop} {roles : List (List Header)} {codes : List Bytes}

/-- The source step and the ledger scan share the invocation, outcome, and
the concrete list of child executions. The list is indexed even on abort. -/
inductive Calls.Dialogues (linked : State → σ → Prop)
    (step : State → σ → World.Frame → Outcome → σ → Prop)
    (w : σ → State → World.Frame → Outcome → List Calls.Visit → Prop) :
    List Invocation → State → σ → List Outcome → State → σ → List (List Calls.Visit) → Prop
  | nil {j z} (base : linked j z) : Dialogues linked step w [] j z [] j z []
  | cons {i : Invocation} {rest j z o t receipts final last vs chunks}
      (pre : linked j z) (entry : linked (i.enter j) z)
      (proof : step (i.enter j) z i.frame o t)
      (observed : w z (i.enter j) i.frame o vs)
      (tail : Dialogues linked step w rest o.pending t receipts final last chunks) :
      Dialogues linked step w (i :: rest) j z (o :: receipts) final last (vs :: chunks)

/-- Replay child visits for any linked state and receipt relation. Only
the per-frame scan and rollback rules depend on the storage profile. -/
theorem callsWithDialoguesOf {link : State → σ → Prop}
    {step : State → σ → World.Frame → Outcome → σ → Prop}
    {w : σ → State → World.Frame → Outcome → List Calls.Visit → Prop}
    {P : Remote.EffectLaw} {caller : World.Address} {calls : List Invocation}
    {j final : State} {receipts : List Outcome} {a b : σ} {ns : List Nat}
    (thread : ∀ ⦃j a f o b⦄, link j a → step j a f o b →
      Remote.pins j.ledger.code ns codes = true →
      ∃ vs, Calls.Scan P j.ledger.code f.owner o j [] vs ∧ w a j f o vs)
    (rollback : ∀ ⦃j a f o b⦄, step j a f o b → o.exit.success = false → o.pending = j)
    (proof : Explains link step calls j a receipts final b)
    (direct : ∀ i ∈ calls, Direct caller i.frame)
    (installed : Remote.pins j.ledger.code ns codes = true) :
    ∃ chunks, Calls.Timeline P caller calls j receipts final chunks ∧
      Calls.Dialogues link step w calls j a receipts final b chunks := by
  induction proof with
  | nil base => exact ⟨[],.nil,.nil base⟩
  | @cons i rest j a o t receipts final last pre entry ran receipt _ ih =>
    have owner := direct i List.mem_cons_self
    have code : (i.enter j).ledger.code = j.ledger.code := by
      unfold Invocation.enter
      split <;> rfl
    obtain ⟨vs,visits,matched⟩ := thread entry receipt (by rw [code]; exact installed)
    rw [owner.2] at visits
    have stable := (watchRun (protect := Executed) (fun _ h => h) code ran).2.2
    obtain ⟨chunks,more,later⟩ := ih (fun i h => direct i (List.mem_cons_of_mem _ h))
      (by rw [stable]; exact installed)
    exact ⟨_,.cons owner ran visits (rollback receipt) more,.cons pre entry receipt matched later⟩

theorem callsWithDialogues {w : σ → State → World.Frame → Outcome → List Calls.Visit → Prop}
    {P : Remote.EffectLaw} {caller : World.Address} {calls : List Invocation}
    {j final : State} {receipts : List Outcome} {a b : σ} {ns : List Nat}
    (thread : ∀ ⦃j a f o b⦄, StrictStep router ds groups encode j a f o b →
      Remote.pins j.ledger.code (targets a) codes = true →
      ∃ vs, Calls.Scan P j.ledger.code f.owner o j [] vs ∧ w a j f o vs)
    (proof : Explains (Online caller rt (fun z t => ready z t ∧ targets z = ns))
      (StrictStep router ds groups encode) calls j a receipts final b)
    (direct : ∀ i ∈ calls, Direct caller i.frame)
    (installed : Remote.pins j.ledger.code ns codes = true) :
    ∃ chunks, Calls.Timeline P caller calls j receipts final chunks ∧
      Calls.Dialogues (Online caller rt (fun z t => ready z t ∧ targets z = ns))
        (StrictStep router ds groups encode) w calls j a receipts final b chunks := by
  refine callsWithDialoguesOf ?_ ?_ proof direct installed
  · intro j a f o b entry step pinned
    apply thread step
    rw [entry.2.2]
    exact pinned
  · intro j a f o b step failed
    cases step.step with
    | abort _ rollback => exact rollback
    | commit _ _ _ _ _ _ _ output =>
      rw [output] at failed
      contradiction

theorem callsTimeline {P : Remote.EffectLaw} {caller : World.Address} {calls : List Invocation}
    {j final : State} {receipts : List Outcome} {a b : σ} {ns : List Nat}
    (thread : ∀ ⦃j a f o b⦄, StrictStep router ds groups encode j a f o b →
      Remote.pins j.ledger.code (targets a) codes = true →
      ∃ vs, Calls.Scan P j.ledger.code f.owner o j [] vs)
    (proof : Explains (Online caller rt (fun z t => ready z t ∧ targets z = ns))
      (StrictStep router ds groups encode) calls j a receipts final b)
    (direct : ∀ i ∈ calls, Direct caller i.frame)
    (installed : Remote.pins j.ledger.code ns codes = true) :
    ∃ chunks, Calls.Timeline P caller calls j receipts final chunks := by
  obtain ⟨chunks,path,_⟩ := callsWithDialogues (w := fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ step pinned => by
      obtain ⟨vs,scan⟩ := thread step pinned
      exact ⟨vs,scan,trivial⟩) proof direct installed
  exact ⟨chunks,path⟩

theorem TokenThread.sessions {caller : World.Address} {calls : List Invocation}
    {j final : State} {receipts : List Outcome} {a b : σ} {ns : List Nat}
    (thread : TokenThread router ds groups encode targets codes)
    (proof : Explains (Online caller rt (fun z t => ready z t ∧ targets z = ns))
      (StrictStep router ds groups encode) calls j a receipts final b)
    (direct : ∀ i ∈ calls, Direct caller i.frame)
    (installed : Remote.pins j.ledger.code ns codes = true) :
    ∃ chunks, Calls.Sessions caller calls j receipts final chunks :=
  callsTimeline (fun _ _ _ _ _ step pinned => by
    obtain ⟨vs,path,_⟩ := thread step pinned
    exact ⟨vs,path⟩) proof direct installed

/-- The transaction boundaries, child lists, and union of relevant keys
are fixed before requesting any relation to token storage. There is only
one initial representation, on the peer ledger before client activation. -/
def Calls.AccountedAt (caller : World.Address) (base : World.Calls.Ledger Accounts)
    (receipts : List Outcome) (final : State) (chunks : List (List Calls.Visit)) :=
    let rs := chunks.flatMap Calls.tokenCalls
    let addrs := rs.map Request.target
    ∀ extra book,
      let observed := Calls.observers rs extra
      let keys := Calls.scope caller rs observed
      Calls.Aligned (Calls.listed addrs) keys caller {ledger := base} book →
      Calls.Separated addrs caller rs observed →
      ∃ last, Calls.Statements (Calls.listed addrs) keys caller receipts chunks book last ∧
        Calls.Aligned (Calls.listed addrs) keys caller final last

def Calls.Accounted (caller : World.Address) (base : World.Calls.Ledger Accounts)
    (entry : State) (calls : List Invocation) (receipts : List Outcome) (final : State) :=
  ∃ chunks, Calls.Sessions caller calls entry receipts final chunks ∧
    Calls.AccountedAt caller base receipts final chunks

/-- Pair this projection with TotalWithChecks for the client's DSL history.
The same deterministic series fixes both the receipts and final ledger. -/
def PeerHistory (init rt : Bytes) (plan : Plan) (ctor : Constructor σ)
    (targets : σ → List Nat) (codes : List Bytes)
    (accounted : World.Address → World.Calls.Ledger Accounts → State → List Invocation →
      List Outcome → State → Prop) : Prop :=
  ∀ {r : Creation.Request} {data code : Bytes} {s : Storage.State} {fee : Nat}
      (peers : World.Calls.Ledger Accounts) (op : Opening) (calls : List Invocation),
    Creation.run (init ++ data) r = .created code s fee →
    World.Calls.precompile r.addr = false →
    (∀ i ∈ calls, Direct r.addr i.frame) →
    (∀ a, invoke ctor r (decode plan.types.length data) = .done a →
      Remote.pins (fun b => if b = r.addr then rt else peers.code b) (targets a) codes = true) →
    ∃ receipts final, series calls (Creation.activate r.addr code s peers op) = some (receipts,final) ∧
      accounted r.addr peers (Creation.activate r.addr code s peers op) calls receipts final

theorem Certified.peerHistory {P : Remote.EffectLaw} {accounted}
    (cert : Certified init rt plan ctor encode inv router events ds groups ready)
    (fixed : FixedPeers targets ds) (routes : Routes roles targets ds)
    (serves : Remote.Supplies roles codes) (services : Remote.Services P roles codes)
    (deliver : ∀ ⦃caller base entry calls receipts final chunks⦄,
      Calls.Timeline P caller calls entry receipts final chunks →
      Remote.Off caller {ledger := base} entry →
      accounted caller base entry calls receipts final) :
    PeerHistory init rt plan ctor targets codes accounted := by
  intro r data code s fee peers op calls deployed native direct installed
  obtain ⟨receipts,final,series,_,_,_,rfl,a,b,source,_,_,steps,_⟩ :=
    cert.totalWithRoles fixed routes serves peers op calls deployed native direct installed
  obtain ⟨chunks,sessions⟩ := callsTimeline
    (fun _ _ _ _ _ step pinned => Calls.enumerateVisits
      (cert.threadedRoles routes services step pinned)) steps direct (installed a source)
  exact ⟨receipts,final,series,deliver sessions fun _ ne =>
    (Creation.others (code := code) (s := s) (peers := peers) (opening := op) ne).2.1⟩

abbrev TokenHistory (init rt : Bytes) (plan : Plan) (ctor : Constructor σ)
    (targets : σ → List Nat) (codes : List Bytes) :=
  PeerHistory init rt plan ctor targets codes Calls.Accounted

theorem Certified.tokenHistory (cert : Certified init rt plan ctor encode inv router events ds groups ready)
    (fixed : FixedPeers targets ds) (routes : Routes roles targets ds)
    (serves : Remote.Supplies roles codes) (ok : Calls.checkRoles roles codes = true) :
    TokenHistory init rt plan ctor targets codes := by
  apply cert.peerHistory fixed routes serves (Calls.checkedServices ok)
  intro caller base entry calls receipts final chunks sessions untouched
  refine ⟨chunks,sessions,?_⟩
  unfold Calls.AccountedAt
  intro rs addrs extra book observed keys start sep
  exact Calls.Sessions.replay sessions (start.reframe untouched) (Calls.enough sep)

end FormalEVM.IR.Auto.Batch.Timed
