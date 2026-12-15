import FormalEVM.IR.Auto.Batch.RoleEffects
import FormalEVM.IR.Auto.Batch.TokenRead

/-!
One entry-state token representation suffices for an arbitrary interleaving
of certified token actions, token queries and other read-only calls. We price
and decode token queries against the most recent book, including after a
failed write. All direct calls are retained even if the parent rolls back.
-/
namespace FormalEVM.IR.Auto.Batch.Timed
open EVM World.Execution DSL.Fixed Coverage FrameProof
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace Calls

/-- This check chooses a replay rule by byte equality. For any other image
only static frames may be entered. No constraint on their answer is used. -/
def checkRoles : List (List Header) → List Bytes → Bool
  | [], [] => true
  | hs :: roles, code :: codes =>
    (if code = Token.code then TokenPeer.supports hs else hs.all Header.view) &&
      checkRoles roles codes
  | _, _ => false

def readOrToken : Remote.EffectLaw := fun _ req j f _ =>
  World.Calls.precompile f.codeAt = false ∧
    if j.ledger.code f.codeAt = Token.code then TokenPeer.supports [req.method] = true
    else req.method.view = true

theorem checkedServices {roles : List (List Header)} {codes : List Bytes}
    (ok : checkRoles roles codes = true) : Remote.Services readOrToken roles codes := by
  induction roles generalizing codes with
  | nil => cases codes <;> first | contradiction | exact True.intro
  | cons hs rs ih =>
    cases codes with
    | nil => contradiction
    | cons c cs =>
      obtain ⟨head,rest⟩ := (Bool.and_eq_true _ _).mp ok
      refine ⟨?_,ih rest⟩
      intro images caller req j f o mem child native loaded _ _
      refine ⟨native,?_⟩
      rw [child.imagesEq,loaded]
      by_cases same : c = Token.code
      · rw [ite_eq_left same] at head ⊢
        exact List.all_eq_true.mpr (fun _ h =>
          List.mem_singleton.mp h ▸ List.all_eq_true.mp head _ mem)
      · rw [ite_eq_right same] at head ⊢
        exact List.all_eq_true.mp head _ mem

structure Visit where
  request : Request
  entry : State
  frame : World.Frame
  outcome : Outcome

/-- Project the child that actually ran to its DSL request and decoded reply.
This is independent of the token book and uses the same two decoders as the machine. -/
def Visit.entryValue (v : Visit) : Request × Reply :=
  (v.request, if v.request.method.view then Remote.decode v.outcome.exit
    else Remote.Token.decode v.outcome.exit)

/-- This list is fixed by the observation certificate before quantifying
over representations or separation. Internal descendants stay in segment. -/
inductive Scan (P : Remote.EffectLaw) (images : Remote.Images) (caller : World.Address) (final : Outcome) :
    State → List Observation → List Visit → Prop
  | done {j} (endSlots : final.observed ≠ [] → final.exit.success = true →
        Remote.Off caller j final.pending) :
      Scan P images caller final j final.observed []
  | step {anchor obs req j f o more}
      (current : Remote.Off caller anchor j)
      (child : Remote.Child images caller req j f)
      (valid : req.method.accepts req.args = true)
      (ran : World.Execution.run j f = some o)
      (kind : P caller req j f o)
      (rest : Scan P images caller final o.pending (obs ++ Remote.segment req f o) more) :
      Scan P images caller final anchor obs (⟨req,j,f,o⟩ :: more)

abbrev Visits := Scan readOrToken

variable {images : Remote.Images} {caller : World.Address} {final : Outcome}
  {j k : State} {front : List Observation} {vs : List Visit}
  {peers : Peers} {keys : Keys} {book : Books} {req : Request} {f : World.Frame}
  {o : Outcome} {extra : Keys}

theorem enumerateVisits {P : Remote.EffectLaw} (h : Remote.Threaded P images caller final j front) :
    ∃ vs, Scan P images caller final j front vs := by
  induction h with
  | done endSlots => exact ⟨_,.done endSlots⟩
  | answered current child valid ran kind _ ih =>
    obtain ⟨_,rest⟩ := ih
    exact ⟨_,.step current child valid ran kind rest⟩

def tokenCalls : List Visit → List Request
  | [] => []
  | v :: tail =>
    if v.entry.ledger.code v.frame.codeAt = Token.code
    then v.request :: tokenCalls tail else tokenCalls tail

def observers (calls : List Request) (extra : Keys) : Keys := fun token cell =>
  (∃ r ∈ calls, r.target = token.val ∧ cell ∈ readCells r) ∨ extra token cell

/-- Both read and write cells belong to the representation. Only a written
cell needs to be separated from other cells on the same token. -/
def Enough (peers : Peers) (keys : Keys) (caller : World.Address) (calls : List Request) :=
  ∀ r ∈ calls, ∀ t : World.Address, r.target = t.val → peers t ∧
    (∀ k ∈ readCells r, keys t k) ∧
    (∀ k ∈ touched caller r, keys t k ∧ Token.Apart (keys t) k)

theorem enough {calls : List Request}
    (sep : Separated (calls.map Request.target) caller calls (observers calls extra)) :
    Enough (listed (calls.map Request.target)) (scope caller calls (observers calls extra))
      caller calls := by
  intro r mem t eq
  have onList : listed (calls.map Request.target) t := List.mem_map.mpr ⟨_,mem,eq⟩
  refine ⟨onList,fun k h => .inr (.inl ⟨r,mem,eq,h⟩),?_⟩
  intro k use
  have key : k ∈ footprint caller t calls :=
    List.mem_flatMap.mpr ⟨r,mem,by simpa only [eq,ite_true] using use⟩
  exact ⟨.inl key,sep t onList k key⟩

def Aligned (peers : Peers) (keys : Keys) (caller : World.Address) (j : State) (book : Books) :=
  ∀ x, peers x → x ≠ caller ∧ DSL.Examples.Token.Reachable (book x) ∧
    Token.Represents (keys x) (project j x) (book x)

theorem Aligned.reframe (h : Aligned peers keys caller j book) (eq : Remote.Off caller j k) :
    Aligned peers keys caller k book := by
  intro x mem
  obtain ⟨ne,live,rep⟩ := h x mem
  exact ⟨ne,live,eq.token ne rep⟩

theorem Aligned.afterPayment {m t} (h : Aligned peers keys caller j book)
    (pay : Payment (keys f.owner) req j f o (book f.owner) t m) :
    Aligned peers keys caller o.pending (put book f.owner t) := by
  intro x mem
  obtain ⟨ne,live,rep⟩ := h x mem
  refine ⟨ne,?_⟩
  by_cases same : x = f.owner
  · subst x
    rw [show put book f.owner t f.owner = t from ite_eq_left rfl]
    exact ⟨pay.reachable,pay.rep⟩
  · rw [show put book f.owner t x = book x from ite_eq_right same]
    have keep : Remote.Off f.owner j o.pending :=
      Remote.Off.patched (congrArg (fun s : State => s.ledger) pay.summary.isolated)
    exact ⟨live,keep.token same rep⟩


/-- One book update for one actual direct child. A failed token action
reverts the entire child frame. A successful action records the unique
DSL transition, physical cells and logs in Payment. -/
inductive Change (keys : Keys) (v : Visit) (book : Books) : Books → Prop
  | getter (other : v.entry.ledger.code v.frame.codeAt ≠ Token.code)
      (isView : v.request.method.view = true) : Change keys v book book
  | read (token : v.entry.ledger.code v.frame.codeAt = Token.code)
      (isView : v.request.method.view = true)
      (reply : ReadOutcome v.request (book v.frame.owner) v.entry v.frame v.outcome) :
      Change keys v book book
  | refused (token : v.entry.ledger.code v.frame.codeAt = Token.code)
      (write : v.request.method.view = false) (failed : v.outcome.exit.success = false)
      (summary : Token.External.Summary (keys v.frame.owner) (book v.frame.owner)
        v.entry v.frame v.outcome) : Change keys v book book
  | paid {t m} (token : v.entry.ledger.code v.frame.codeAt = Token.code)
      (write : v.request.method.view = false) (ok : v.outcome.exit.success = true)
      (pay : Payment (keys v.frame.owner) v.request v.entry v.frame v.outcome
        (book v.frame.owner) t m) : Change keys v book (put book v.frame.owner t)

/-- The execution path is independent of the abstract book. A new family of
services supplies a representation, a single-call relation and a local rule
below. Branches and subsequent invocations are handled once. -/
inductive ReplayBy {β : Type} (ready : State → β → Prop) (effect : Visit → β → β → Prop) :
    List Visit → β → β → Prop
  | done {b} : ReplayBy ready effect [] b b
  | step {v vs b next last} (start : ready v.entry b)
      (change : effect v b next)
      (atEnd : ready v.outcome.pending next)
      (tail : ReplayBy ready effect vs next last) :
      ReplayBy ready effect (v :: vs) b last

abbrev Replay (peers : Peers) (keys : Keys) (caller : World.Address) :=
  ReplayBy (Aligned peers keys caller) (Change keys)

structure BookRules {β : Type} (P : Remote.EffectLaw) (caller : World.Address) (images : Remote.Images)
    (ready : State → β → Prop) (effect : Visit → β → β → Prop)
    (includeVisit : Visit → Prop) : Prop where
  reframe : ∀ ⦃j k b⦄, ready j b → Remote.Off caller j k → ready k b
  step : ∀ ⦃req j f o b⦄, Remote.Child images caller req j f →
    req.method.accepts req.args = true → World.Execution.run j f = some o → P caller req j f o →
    ready j b → includeVisit ⟨req,j,f,o⟩ →
    ∃ next, effect ⟨req,j,f,o⟩ b next ∧ ready o.pending next

theorem Scan.replayBy {β : Type} {book : β} {P} {ready : State → β → Prop} {effect includeVisit}
    (path : Scan P images caller final j front vs)
    (rules : BookRules P caller images ready effect includeVisit)
    (entry : ready j book) (covered : ∀ v ∈ vs, includeVisit v) :
    ∃ last, ReplayBy ready effect vs book last ∧
      (final.observed ≠ [] → final.exit.success = true → ready final.pending last) := by
  induction path generalizing book with
  | done endSlots =>
    exact ⟨book,.done,fun seen ok => rules.reframe entry (endSlots seen ok)⟩
  | step current child valid ran kind _ ih =>
    have start := rules.reframe entry current
    obtain ⟨next,change,atEnd⟩ :=
      rules.step child valid ran kind start (covered _ List.mem_cons_self)
    obtain ⟨last,replay,commit⟩ := ih atEnd (fun v h => covered v (List.mem_cons_of_mem _ h))
    exact ⟨last,.step start change atEnd replay,commit⟩

variable {v w : Visit} {last : Books}

theorem Visits.first (h : Visits images caller final j front (v :: vs)) :
    Remote.Child images caller v.request v.entry v.frame ∧
    Visits images caller final v.outcome.pending
      (front ++ Remote.segment v.request v.frame v.outcome) vs := by
  cases h with
  | step _ child _ _ _ rest => exact ⟨child,rest⟩

theorem Replay.payment (h : Replay peers keys caller (v :: vs) book last)
    (write : v.request.method.view = false) (ok : v.outcome.exit.success = true) :
    ∃ t m, v.entry.ledger.code v.frame.codeAt = Token.code ∧
      Payment (keys v.frame.owner) v.request v.entry v.frame v.outcome (book v.frame.owner) t m ∧
      Replay peers keys caller vs (put book v.frame.owner t) last := by
  cases h with
  | step _ change _ tail =>
    cases change with
    | getter _ isView | read _ isView _ => rw [write] at isView; contradiction
    | refused _ _ failed _ => rw [ok] at failed; contradiction
    | paid token _ _ pay => exact ⟨_,_,token,pay,tail⟩

theorem Replay.refused (h : Replay peers keys caller (v :: vs) book last)
    (write : v.request.method.view = false) (failed : v.outcome.exit.success = false) :
    v.outcome.pending = v.entry ∧ Replay peers keys caller vs book last := by
  cases h with
  | step _ change _ tail =>
    cases change with
    | getter _ isView | read _ isView _ => rw [write] at isView; contradiction
    | paid _ _ ok _ => rw [ok] at failed; contradiction
    | refused _ _ _ summary => exact ⟨summary.rollback failed,tail⟩

theorem Replay.query (h : Replay peers keys caller (v :: vs) book last)
    (token : v.entry.ledger.code v.frame.codeAt = Token.code)
    (isView : v.request.method.view = true) :
    ReadOutcome v.request (book v.frame.owner) v.entry v.frame v.outcome ∧
      Replay peers keys caller vs book last := by
  cases h with
  | step _ change _ tail =>
    cases change with
    | getter other _ => contradiction
    | read _ _ reply => exact ⟨reply,tail⟩
    | refused _ write _ _ | paid _ write _ _ => rw [write] at isView; contradiction

/-- Observable consecutive write and read with the same target. The reply
is priced against the actual read frame and decoded against the unique
post-state of the preceding payment. The parent can still revert later. -/
theorem Replay.readAfterPayment (h : Replay peers keys caller (v :: w :: vs) book last)
    (calls : Visits images caller final j front (v :: w :: vs))
    (same : v.request.target = w.request.target)
    (write : v.request.method.view = false) (ok : v.outcome.exit.success = true)
    (isView : w.request.method.view = true) :
    ∃ t m, Payment (keys v.frame.owner) v.request v.entry v.frame v.outcome (book v.frame.owner) t m ∧
      ReadOutcome w.request t w.entry w.frame w.outcome ∧
      Replay peers keys caller vs (put book v.frame.owner t) last := by
  obtain ⟨t,m,token,pay,next⟩ := h.payment write ok
  obtain ⟨a,rest⟩ := calls.first
  have b := rest.first.1
  have addr : w.frame.codeAt = v.frame.codeAt :=
    Fin.ext (b.target.symm.trans (same.symm.trans a.target))
  have installed : w.entry.ledger.code w.frame.codeAt = Token.code := by
    rw [b.imagesEq,addr,←a.imagesEq,token]
  have owner := b.direct.symm.trans (addr.trans a.direct)
  obtain ⟨reply,tail⟩ := next.query installed isView
  rw [show put book v.frame.owner t w.frame.owner = t from ite_eq_left owner] at reply
  exact ⟨t,m,pay,reply,tail⟩

theorem oneStep (child : Remote.Child images caller req j f)
    (valid : req.method.accepts req.args = true)
    (ran : World.Execution.run j f = some o)
    (mode : readOrToken caller req j f o)
    (entry : Aligned peers keys caller j book)
    (used : Enough peers keys caller (tokenCalls (⟨req,j,f,o⟩ :: vs))) :
    ∃ next, Change keys ⟨req,j,f,o⟩ book next ∧ Aligned peers keys caller o.pending next ∧
      Enough peers keys caller (tokenCalls vs) := by
  obtain ⟨native,mode⟩ := mode
  have readOnly : req.method.view = true → Aligned peers keys caller o.pending book := by
    intro isView
    apply entry.reframe
    intro addr _
    rw [(World.Execution.readOnly ran (child.static isView)).1]
  simp only [tokenCalls] at used
  by_cases token : j.ledger.code f.codeAt = Token.code
  case neg =>
    rw [ite_eq_right token] at mode used
    exact ⟨book,.getter token mode,readOnly mode,used⟩
  rw [ite_eq_left token] at mode used
  have tail : Enough peers keys caller (tokenCalls vs) :=
    fun r mem => used r (List.mem_cons_of_mem _ mem)
  obtain ⟨known,reads,writes⟩ :=
    used _ List.mem_cons_self f.owner (child.target.trans (congrArg Fin.val child.direct))
  obtain ⟨_,live,rep⟩ := entry f.owner known
  have effects := TokenPeer.effects mode
  have loaded : images f.codeAt = Token.code := by rw [←child.imagesEq,token]
  cases isView : req.method.view with
  | true =>
    have reply := readOutcome effects List.mem_cons_self isView valid child ran native loaded live rep reads
    exact ⟨book,.read token isView reply,readOnly isView,tail⟩
  | false =>
    obtain ⟨_,m,_,tag,decoded,args,result⟩ :=
      effects.service List.mem_cons_self child native loaded valid ran
    have covers := coversTouched (e := context j f) tag isView args (congrArg Fin.val child.sender) writes
    obtain ⟨summary,paid⟩ := result _ _ live rep covers
    cases ok : o.exit.success with
    | false =>
      exact ⟨book,.refused token isView ok summary,by rw [summary.rollback ok]; exact entry,tail⟩
    | true =>
      have success := paid isView ok
      obtain ⟨log,t,post,reachable,after,logs⟩ := success.transition
      have receipt : Payment (keys f.owner) req j f o (book f.owner) t m :=
        ⟨tag,ran,decoded,args,live,rep,covers,summary,success,reachable,after,log,post,logs⟩
      exact ⟨_,.paid token isView ok receipt,entry.afterPayment receipt,tail⟩

theorem tokenRules : BookRules readOrToken caller images (Aligned peers keys caller) (Change keys)
    (fun v => Enough peers keys caller (tokenCalls [v])) := by
  refine ⟨fun _ _ _ h eq => h.reframe eq,?_⟩
  intro req j f o b child valid ran kind start covered
  obtain ⟨next,change,atEnd,_⟩ := oneStep child valid ran kind start covered
  exact ⟨next,change,atEnd⟩

theorem Enough.single (used : Enough peers keys caller (tokenCalls vs)) (v : Visit) (h : v ∈ vs) :
    Enough peers keys caller (tokenCalls [v]) := by
  induction vs with
  | nil => contradiction
  | cons w ws ih =>
    simp only [tokenCalls] at used
    rcases List.mem_cons.mp h with rfl | later
    · simp only [tokenCalls]
      split
      · next hit =>
        rw [ite_eq_left hit] at used
        exact fun r mem => used r (by cases List.mem_singleton.mp mem; exact List.mem_cons_self)
      · exact fun _ h => False.elim (List.not_mem_nil h)
    · apply ih _ later
      split at used
      · exact fun r h => used r (List.mem_cons_of_mem _ h)
      · exact used

theorem Visits.replay (path : Visits images caller final j front vs)
    (entry : Aligned peers keys caller j book)
    (used : Enough peers keys caller (tokenCalls vs)) :
    ∃ last, Replay peers keys caller vs book last ∧
      (final.observed ≠ [] → final.exit.success = true →
        Aligned peers keys caller final.pending last) :=
  path.replayBy tokenRules entry used.single

/-- A call may depend on a reply to an earlier request, so the union of
observed keys is taken over the actual child list, without speculating on
the answers. There is no intermediate state or success premise. -/
def Interpreted (images : Remote.Images) (caller : World.Address) (final : Outcome) (j : State) :=
  ∃ vs, Visits images caller final j [] vs ∧
    let calls := tokenCalls vs
    let ns := calls.map Request.target
    ∀ extra book,
      let keys := scope caller calls (observers calls extra)
      Aligned (listed ns) keys caller j book →
      Separated ns caller calls (observers calls extra) →
      ∃ last, Replay (listed ns) keys caller vs book last ∧
        (final.observed ≠ [] → final.exit.success = true →
          Aligned (listed ns) keys caller final.pending last)

theorem interpret (h : Remote.Threaded readOrToken images caller final j []) :
    Interpreted images caller final j := by
  obtain ⟨vs,path⟩ := enumerateVisits h
  exact ⟨vs,path,fun _ _ entry sep => Visits.replay path entry (enough sep)⟩

end Calls

variable {σ : Type} {init rt : Bytes} {plan : Plan} {ctor : Constructor σ}
    {encode targets : σ → List Nat} {inv : σ → Prop} {router : Bucket.Plan}
    {events : List Event} {ds : List (Endpoint σ)} {groups : List (Group σ)}
    {ready : σ → Storage.State → Prop} {roles : List (List Header)} {codes : List Bytes}

def TokenThread (router : Bucket.Plan) (ds : List (Endpoint σ)) (groups : List (Group σ))
    (encode targets : σ → List Nat) (codes : List Bytes) :=
  ∀ ⦃j a f o b⦄, StrictStep router ds groups encode j a f o b →
    Remote.pins j.ledger.code (targets a) codes = true →
    Calls.Interpreted j.ledger.code f.owner o j

theorem Certified.tokenThread (v : Certified init rt plan ctor encode inv router events ds groups ready)
    (routes : Routes roles targets ds) (check : Calls.checkRoles roles codes = true) :
    TokenThread router ds groups encode targets codes :=
  fun _ _ _ _ _ step pinned =>
    Calls.interpret (v.threadedRoles routes (Calls.checkedServices check) step pinned)

end FormalEVM.IR.Auto.Batch.Timed
