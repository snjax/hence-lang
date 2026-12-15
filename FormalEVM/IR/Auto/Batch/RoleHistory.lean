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

/-- Local execution cannot write any other owner's persistent slots.
This covers successful methods with no calls and unsuccessful call attempts
that did not enter a child. -/
private theorem quiet {j : State} {p : Process} {o : Outcome}
    (tree : Watched (fun _ _ _ => False) j p o)
    (prior : Off p.env.owner j p.journal) : Off p.env.owner j o.pending := by
  induction tree with
  | next move _ ih =>
    have step := Gate.localStep move
    rw [← step.owner]
    apply ih
    rw [step.owner]
    exact prior.trans fun a ne => (step.foreign a ne).persistent
  | halt stop =>
    simp only [close]
    split
    · exact prior
    · exact fun _ _ => rfl
  | enter _ _ impossible => contradiction

theorem Off.unobserved {j : State} {f : World.Frame} {o : Outcome}
    (ran : run j f = some o) (empty : o.observed = []) : Off f.owner j o.pending := by
  have tree := (watchRun (protect := Executed) (fun _ h => h) rfl ran).2.1
  exact quiet (Gate.noCalls tree empty) (fun _ _ => rfl)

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
inductive Sessions (caller : World.Address) :
    List Invocation → State → List Outcome → State → List (List Visit) → Prop
  | nil {j : State} : Sessions caller [] j [] j []
  | cons {i : Invocation} {rest j o receipts final vs chunks}
      (direct : Direct caller i.frame)
      (ran : World.Execution.run (i.enter j) i.frame = some o)
      (visits : Visits (i.enter j).ledger.code caller o (i.enter j) [] vs)
      (rollback : o.exit.success = false → o.pending = i.enter j)
      (tail : Sessions caller rest o.pending receipts final chunks) :
      Sessions caller (i :: rest) j (o :: receipts) final (vs :: chunks)

/-- Apply the book of tentative token changes exactly on parent success. -/
def settle (o : Outcome) (before tentative : Books) : Books :=
  if o.exit.success then tentative else before

inductive Statements (peers : Peers) (keys : Keys) (caller : World.Address) :
    List Outcome → List (List Visit) → Books → Books → Prop
  | nil {b} : Statements peers keys caller [] [] b b
  | cons {o receipts vs chunks b tentative last}
      (within : Replay peers keys caller vs b tentative)
      (post : Aligned peers keys caller o.pending (settle o b tentative))
      (tail : Statements peers keys caller receipts chunks (settle o b tentative) last) :
      Statements peers keys caller (o :: receipts) (vs :: chunks) b last

variable {caller : World.Address} {j final : State} {calls : List Invocation}
    {receipts : List Outcome} {chunks : List (List Visit)} {vs : List Visit}
    {peers : Peers} {keys : Keys} {book : Books} {o : Outcome}

theorem Visits.empty {images : Remote.Images} {front : List Observation}
    (path : Visits images caller o j front vs) (empty : o.observed = []) :
    front = [] ∧ vs = [] := by
  induction path with
  | done => exact ⟨empty,rfl⟩
  | step _ _ _ _ _ _ ih =>
    have impossible := ih.1
    simp [Remote.segment] at impossible

theorem Sessions.replay (history : Sessions caller calls j receipts final chunks)
    (start : Aligned peers keys caller j book)
    (used : Enough peers keys caller (chunks.flatMap tokenCalls)) :
    ∃ last, Statements peers keys caller receipts chunks book last ∧
      Aligned peers keys caller final last := by
  induction history generalizing book with
  | nil => exact ⟨book,.nil,start⟩
  | @cons i rest j o outs final vs chunks direct ran visits rollback _ ih =>
    have entry := start.reframe (Remote.Off.opening _ _ i)
    rw [List.flatMap_cons] at used
    obtain ⟨tentative,within,commit⟩ := visits.replay entry
      (fun r h => used r (List.mem_append_left _ h))
    have post : Aligned peers keys caller o.pending (settle o book tentative) := by
      unfold settle
      cases succ : o.exit.success with
      | false => rw [rollback succ]; exact entry
      | true =>
        by_cases empty : o.observed = []
        · have localOnly := Remote.Off.unobserved ran empty
          rw [direct.2] at localOnly
          cases (visits.empty empty).2
          cases within
          exact entry.reframe localOnly
        · exact commit empty succ
    obtain ⟨last,further,aligned⟩ := ih post
      (fun r h => used r (List.mem_append_right _ h))
    exact ⟨last,.cons within post further,aligned⟩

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

theorem TokenThread.sessions {caller : World.Address} {calls : List Invocation}
    {j final : State} {receipts : List Outcome} {a b : σ} {ns : List Nat}
    (thread : TokenThread router ds groups encode targets codes)
    (proof : Explains (Online caller rt (fun z t => ready z t ∧ targets z = ns))
      (StrictStep router ds groups encode) calls j a receipts final b)
    (direct : ∀ i ∈ calls, Direct caller i.frame)
    (installed : Remote.pins j.ledger.code ns codes = true) :
    ∃ chunks, Calls.Sessions caller calls j receipts final chunks := by
  induction proof with
  | nil => exact ⟨[],.nil⟩
  | @cons i rest j a o t receipts final last _ entry ran step _ ih =>
    have owner := direct i List.mem_cons_self
    have code : (i.enter j).ledger.code = j.ledger.code := by
      unfold Invocation.enter
      split <;> rfl
    have pinned : Remote.pins (i.enter j).ledger.code (targets a) codes = true := by
      rw [code,entry.2.2]; exact installed
    obtain ⟨vs,visits,_⟩ := thread step pinned
    rw [owner.2] at visits
    have stable := (watchRun (protect := Executed) (fun _ h => h) code ran).2.2
    obtain ⟨chunks,more⟩ := ih (fun i h => direct i (List.mem_cons_of_mem _ h))
      (by rw [stable]; exact installed)
    refine ⟨_,.cons owner ran visits ?_ more⟩
    intro failed
    cases step.step with
    | abort _ rollback => exact rollback
    | commit _ _ _ _ _ _ _ output =>
      rw [output] at failed
      contradiction

/-- The transaction boundaries, child lists, and union of relevant keys
are fixed before requesting any relation to token storage. There is only
one initial representation, on the peer ledger before client activation. -/
def Calls.Accounted (caller : World.Address) (base : World.Calls.Ledger Accounts)
    (entry : State) (calls : List Invocation) (receipts : List Outcome) (final : State) :=
  ∃ chunks, Calls.Sessions caller calls entry receipts final chunks ∧
    let rs := chunks.flatMap Calls.tokenCalls
    let addrs := rs.map Request.target
    ∀ extra book,
      let observed := Calls.observers rs extra
      let keys := Calls.scope caller rs observed
      Calls.Aligned (Calls.listed addrs) keys caller {ledger := base} book →
      Calls.Separated addrs caller rs observed →
      ∃ last, Calls.Statements (Calls.listed addrs) keys caller receipts chunks book last ∧
        Calls.Aligned (Calls.listed addrs) keys caller final last

/-- Pair this projection with TotalWithChecks for the client's DSL history.
The same deterministic series fixes both the receipts and final ledger. -/
def TokenHistory (init rt : Bytes) (plan : Plan) (ctor : Constructor σ)
    (targets : σ → List Nat) (codes : List Bytes) :=
  ∀ {r : Creation.Request} {data code : Bytes} {s : Storage.State} {fee : Nat}
      (peers : World.Calls.Ledger Accounts) (op : Opening) (calls : List Invocation),
    Creation.run (init ++ data) r = .created code s fee →
    World.Calls.precompile r.addr = false →
    (∀ i ∈ calls, Direct r.addr i.frame) →
    (∀ a, invoke ctor r (decode plan.types.length data) = .done a →
      Remote.pins (fun b => if b = r.addr then rt else peers.code b) (targets a) codes = true) →
    ∃ receipts final, series calls (Creation.activate r.addr code s peers op) = some (receipts,final) ∧
      Calls.Accounted r.addr peers (Creation.activate r.addr code s peers op) calls receipts final

theorem Certified.tokenHistory (cert : Certified init rt plan ctor encode inv router events ds groups ready)
    (fixed : FixedPeers targets ds) (routes : Routes roles targets ds)
    (serves : Remote.Supplies roles codes) (ok : Calls.checkRoles roles codes = true) :
    TokenHistory init rt plan ctor targets codes := by
  intro r data code s fee peers op calls deployed native direct installed
  obtain ⟨receipts,final,series,_,_,_,rfl,a,b,source,_,_,steps,_⟩ :=
    cert.totalWithRoles fixed routes serves peers op calls deployed native direct installed
  obtain ⟨chunks,sessions⟩ := (cert.tokenThread routes ok).sessions steps direct (installed a source)
  refine ⟨receipts,final,series,chunks,sessions,?_⟩
  intro rs addrs extra book observed keys start sep
  have untouched : Remote.Off r.addr {ledger := peers} (Creation.activate r.addr code s peers op) :=
    fun _ ne => (Creation.others (code := code) (s := s) (peers := peers) (opening := op) ne).2.1
  exact sessions.replay (start.reframe untouched) (Calls.enough sep)

end FormalEVM.IR.Auto.Batch.Timed
