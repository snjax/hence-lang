import Hence.DSL.Fixed.Dialogue
import Hence.IR.Auto.Batch.Roles
import Hence.IR.Auto.Batch.Realized
import Hence.IR.Auto.Batch.TokenPeer
import Hence.IR.Auto.Remote.Total

/-!
Instantiating a role certificate for each direct child of a Fixed call.
The role determines the installed image and the allowed headers. A law
describes the outcome of a particular execution, including its pre-state.
Calls followed by a parent rollback remain observable but do not commit.
-/
namespace Hence.IR.Auto.FrameProof.Remote
open EVM DSL.Fixed World.Execution

abbrev EffectLaw := World.Address → Request → State → World.Frame → Outcome → Prop

def Service (P : EffectLaw) (hs : List Header) (code : Bytes) : Prop :=
  ∀ ⦃images caller req j f o⦄, req.method ∈ hs → Child images caller req j f →
    World.Calls.precompile f.codeAt = false → images f.codeAt = code →
    req.method.accepts req.args = true → World.Execution.run j f = some o → P caller req j f o

def Services (P : EffectLaw) : List (List Header) → List Bytes → Prop
  | [], [] => True
  | hs :: rs, c :: cs => Service P hs c ∧ Services P rs cs
  | _, _ => False

variable {P Q : EffectLaw} {roles : List (List Header)} {codes : List Bytes}
    {images : Images} {ns : List Nat} {caller : World.Address} {req : Request}
    {j : State} {f : World.Frame} {o : Outcome}

theorem Service.weaken {hs : List Header} {c : Bytes} (s : Service P hs c)
    (imp : ∀ caller req j f o, P caller req j f o → Q caller req j f o) : Service Q hs c :=
  fun _ _ _ _ _ _ mem child native loaded valid ran =>
    imp _ _ _ _ _ (s mem child native loaded valid ran)

theorem Services.routed (services : Services P roles codes)
    (pinned : pins images ns codes = true) (used : Routed roles ns req)
    (child : Child images caller req j f) (valid : req.method.accepts req.args = true)
    (ran : World.Execution.run j f = some o) : P caller req j f o := by
  induction codes generalizing roles ns with
  | nil => cases roles <;> cases ns <;> contradiction
  | cons c cs ih =>
    cases roles with
    | nil => contradiction
    | cons hs rs =>
      cases ns with
      | nil => contradiction
      | cons a ns =>
        obtain ⟨head,tail⟩ := (show Service P hs c ∧ Services P rs cs from services)
        obtain ⟨here,rest⟩ := (Bool.and_eq_true _ _).mp pinned
        rcases used with ⟨addr,h⟩ | later
        · rw [← addr,child.target] at here
          simp [registered,f.codeAt.isLt] at here
          exact head h child here.1 here.2 valid ran
        · exact ih tail rest later

/-- The request invariant may depend on the parent entry context. Only
    the installed images and caller must remain fixed during the scan. -/
def Rule (P : EffectLaw) (images : Images) (caller : World.Address) (allowed : Request → Prop) :=
  ∀ ⦃req j f o⦄, allowed req → Child images caller req j f →
    req.method.accepts req.args = true → World.Execution.run j f = some o → P caller req j f o

theorem Services.rule (services : Services P roles codes)
    (pinned : pins images ns codes = true) : Rule P images caller (Routed roles ns) :=
  fun _ _ _ _ => services.routed pinned

/-- The child and its descendants occupy one contiguous segment. A deeper
    callback is not mistaken for a new call made by this parent. -/
def segment (req : Request) (f : World.Frame) (o : Outcome) : List Observation :=
  ⟨if req.method.view then .staticCall else .call 0, f, o.exit, o.gasLeft⟩ :: o.observed

inductive Delivered (P : EffectLaw) (images : Images) (caller : World.Address) :
    List Observation → List Observation → Prop
  | done {obs} : Delivered P images caller obs obs
  | answered {obs last req j f o}
      (child : Child images caller req j f) (valid : req.method.accepts req.args = true)
      (ran : World.Execution.run j f = some o) (response : P caller req j f o)
      (tail : Delivered P images caller (obs ++ segment req f o) last) :
      Delivered P images caller obs last

theorem Delivered.extendsBy {front last : List Observation}
    (h : Delivered P images caller front last) : ∃ xs, front ++ xs = last := by
  induction h with
  | done => exact ⟨[],List.append_nil _⟩
  | answered _ _ _ _ _ ih =>
    obtain ⟨xs,eq⟩ := ih
    rw [List.append_assoc] at eq
    exact ⟨_,eq⟩

/-- Iterate a delivery in execution order. The next direct call begins after
    all observations produced by its predecessor, including nested calls. -/
theorem Delivered.firstChild {front xs : List Observation} {x : Observation}
    (h : Delivered P images caller front (front ++ x :: xs)) :
    ∃ req j o ys, Child images caller req j x.frame ∧ req.method.accepts req.args = true ∧
      World.Execution.run j x.frame = some o ∧ P caller req j x.frame o ∧
      x.kind = (if req.method.view then .staticCall else .call 0) ∧
      x.exit = o.exit ∧ x.gasLeft = o.gasLeft ∧ xs = o.observed ++ ys ∧
      Delivered P images caller (front ++ x :: o.observed) (front ++ x :: xs) := by
  generalize eq : front ++ x :: xs = last at h
  cases h with
  | done =>
    have len := congrArg List.length eq
    simp at len
  | answered child valid ran response tail =>
    obtain ⟨ys,app⟩ := tail.extendsBy
    rw [List.append_assoc,← eq] at app
    have both := List.append_cancel_left app
    simp only [segment,List.cons_append,List.cons.injEq] at both
    obtain ⟨rfl,rfl⟩ := both
    exact ⟨_,_,_,ys,child,valid,ran,response,rfl,rfl,rfl,rfl,eq.symm ▸ tail⟩

/-- Persistent slots, excluding the caller. Warmth, refund, logs, depth and
    the transient guard may all change between two direct children. -/
def Off (caller : World.Address) (before after : State) : Prop :=
  ∀ addr, addr ≠ caller → after.ledger.state.current addr = before.ledger.state.current addr

variable {before next : State} {final : Outcome} {front : List Observation}

theorem Off.trans (h : Off caller before j) (k : Off caller j next) :
    Off caller before next := fun addr ne => (k addr ne).trans (h addr ne)

theorem Off.patched {t : Storage.State}
    (eq : next.ledger = (patch j caller t).ledger) : Off caller j next := by
  intro addr ne
  rw [eq]
  exact ite_eq_right ne

theorem Off.static (h : Off caller before j) (actual : World.Execution.run j f = some o)
    (ro : f.readOnly = true) : Off caller o.pending before := by
  intro addr ne
  rw [(World.Execution.readOnly actual ro).1]
  exact (h addr ne).symm

theorem Off.token {addr : World.Address} {keys : Token.Scope} {s : DSL.State}
    (h : Off caller before j) (ne : addr ≠ caller)
    (rep : Token.Represents keys (project before addr) s) :
    Token.Represents keys (project j addr) s := by
  intro k hk
  change j.ledger.state.current addr k.slot = _
  rw [h addr ne]
  exact rep k hk

/-- The local intervals *between* direct calls preserve foreign gates too.
    Across the child itself this needs a separate local execution proof. -/
structure Between (caller : World.Address) (before after : State) : Prop where
  storage : Off caller before after
  gates : ∀ addr, addr ≠ caller →
    after.ledger.state.transient addr 0 = before.ledger.state.transient addr 0

theorem Between.trans (h : Between caller before j) (k : Between caller j next) :
    Between caller before next :=
  ⟨h.storage.trans k.storage,fun addr ne => (k.gates addr ne).trans (h.gates addr ne)⟩

theorem Between.free (h : Between caller before j) (x : World.Address) (ne : x ≠ caller)
    (zero : before.ledger.state.transient x 0 = 0) : j.ledger.state.transient x 0 = 0 :=
  (h.gates x ne).trans zero

theorem Between.patched {t : Storage.State}
    (eq : next.ledger = (patch j caller t).ledger) : Between caller j next :=
  ⟨Off.patched eq,by intro addr _; rw [eq]; rfl⟩

theorem Between.static (h : Between caller before j) (actual : World.Execution.run j f = some o)
    (ro : f.readOnly = true) : Between caller o.pending before := by
  refine ⟨h.storage.static actual ro,?_⟩
  intro addr ne
  rw [(World.Execution.readOnly actual ro).1,h.gates addr ne]

/-- Each direct child starts from the previous pending storage of every
    peer. A successful parent with child observations commits the last such
    storage. No commit is claimed after a parent rollback. -/
inductive Threaded (P : EffectLaw) (images : Images) (caller : World.Address)
    (final : Outcome) : State → List Observation → Prop
  | done {anchor}
      (commit : final.observed ≠ [] → final.exit.success = true → Between caller anchor final.pending) :
      Threaded P images caller final anchor final.observed
  | answered {anchor obs req j f o}
      (current : Between caller anchor j)
      (child : Child images caller req j f) (valid : req.method.accepts req.args = true)
      (ran : World.Execution.run j f = some o) (response : P caller req j f o)
      (tail : Threaded P images caller final o.pending (obs ++ segment req f o)) :
      Threaded P images caller final anchor obs

theorem Threaded.rebase (h : Threaded P images caller final j front)
    (eq : Between caller before j) : Threaded P images caller final before front := by
  cases h with
  | done commit => exact .done (fun seen ok => eq.trans (commit seen ok))
  | answered current child valid ran response tail =>
    exact .answered (eq.trans current) child valid ran response tail

theorem Threaded.delivered (h : Threaded P images caller final j front) :
    Delivered P images caller front final.observed := by
  induction h with
  | done => exact .done
  | answered _ child valid ran response _ ih => exact .answered child valid ran response ih

/-- Splitting off one child exposes its actual outcome and keeps the next
    step anchored at the child's pending storage, including after rollback. -/
theorem Threaded.firstChild {x : Observation} {xs : List Observation}
    (h : Threaded P images caller final before front)
    (nextObs : final.observed = front ++ x :: xs) :
    ∃ req j o ys, Between caller before j ∧ Child images caller req j x.frame ∧
      req.method.accepts req.args = true ∧ World.Execution.run j x.frame = some o ∧
      P caller req j x.frame o ∧ x.kind = (if req.method.view then .staticCall else .call 0) ∧
      x.exit = o.exit ∧ x.gasLeft = o.gasLeft ∧ xs = o.observed ++ ys ∧
      Threaded P images caller final o.pending (front ++ x :: o.observed) := by
  cases h with
  | done =>
    have len := congrArg List.length nextObs
    simp at len
  | answered current child valid ran response tail =>
    obtain ⟨ys,app⟩ := tail.delivered.extendsBy
    rw [List.append_assoc,nextObs] at app
    have both := List.append_cancel_left app
    simp only [segment,List.cons_append,List.cons.injEq] at both
    obtain ⟨rfl,rfl⟩ := both
    exact ⟨_,_,_,ys,current,child,valid,ran,response,rfl,rfl,rfl,rfl,tail⟩

theorem Threaded.commit (h : Threaded P images caller final before final.observed)
    (seen : final.observed ≠ []) (ok : final.exit.success = true) :
    Between caller before final.pending := by
  cases h with
  | done commit => exact commit seen ok
  | answered _ _ _ _ _ tail =>
    obtain ⟨_,eq⟩ := tail.delivered.extendsBy
    have len := congrArg List.length eq
    simp [segment] at len

end Hence.IR.Auto.FrameProof.Remote

namespace Hence.IR.Auto.Batch.Timed.Calls
open DSL.Fixed World.Execution FrameProof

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
        Remote.Between caller j final.pending) :
      Scan P images caller final j final.observed []
  | step {anchor obs req j f o more}
      (current : Remote.Between caller anchor j)
      (child : Remote.Child images caller req j f)
      (valid : req.method.accepts req.args = true)
      (ran : World.Execution.run j f = some o)
      (kind : P caller req j f o)
      (rest : Scan P images caller final o.pending (obs ++ Remote.segment req f o) more) :
      Scan P images caller final anchor obs (⟨req,j,f,o⟩ :: more)

theorem Scan.rebase {P images caller final j obs vs before} (h : Scan P images caller final j obs vs)
    (eq : Remote.Between caller before j) : Scan P images caller final before obs vs := by
  cases h with
  | done commit => exact .done (fun seen ok => eq.trans (commit seen ok))
  | step current child valid ran response tail =>
    exact .step (eq.trans current) child valid ran response tail

theorem Scan.threaded {P images caller final j obs vs} (h : Scan P images caller final j obs vs) :
    Remote.Threaded P images caller final j obs := by
  induction h with
  | done endSlots => exact .done endSlots
  | step current child valid ran response _ ih => exact .answered current child valid ran response ih

end Hence.IR.Auto.Batch.Timed.Calls

namespace Hence.IR.Auto.FrameProof.Remote
open EVM DSL.Fixed World.Execution Batch.Timed.Calls
variable {P : EffectLaw} {roles : List (List Header)} {codes : List Bytes} {ns : List Nat}
    {j : State} {f : World.Frame} {o : Outcome} {req : Request}

/-- A successful strict program must account for the very same children
as the storage scan. A refused call at the depth limit has no child. -/
def Matches {α : Type} (flow : DSL.Fixed.Flow α) (o : Outcome) (vs : List Batch.Timed.Calls.Visit)
    (post : α → Prop) :=
  o.exit.success = true → Dialogue.Strict flow →
    ∃ r, flow.replay (vs.map Visit.entryValue) = some (.success r) ∧ post r

theorem Matches.imp {α : Type} {flow : DSL.Fixed.Flow α} {vs} {pre post : α → Prop}
    (h : Matches flow o vs pre) (weaken : ∀ r, pre r → post r) : Matches flow o vs post := by
  intro ok strict
  obtain ⟨r,path,result⟩ := h ok strict
  exact ⟨r,path,weaken r result⟩

theorem Matches.deep {α : Type} {k : Reply → DSL.Fixed.Flow α} {vs} {post : α → Prop}
    (rest : Matches (k .reverted) o vs post) : Matches (.call req k) o vs post := by
  intro ok strict
  obtain ⟨_,path,_⟩ := rest ok (strict.next _)
  rw [strict.stop] at path
  cases vs <;> simp [DSL.Fixed.Flow.replay] at path

theorem Matches.cons {α : Type} {k : Reply → DSL.Fixed.Flow α} {vs} {reply : Reply} {a : Outcome}
    {post : α → Prop} (eq : Visit.entryValue ⟨req,j,f,a⟩ = (req, reply))
    (rest : Matches (k reply) o vs post) : Matches (.call req k) o (⟨req,j,f,a⟩ :: vs) post := by
  intro ok strict
  obtain ⟨r,path,result⟩ := rest ok (strict.next _)
  exact ⟨r,by simp only [List.map_cons,eq,DSL.Fixed.Flow.replay,↓reduceIte,path],result⟩

variable {σ : Type} {post : Postcondition σ} {held : Bool}
    {obs : List Observation} {prog : DSL.Fixed.Flow (DSL.Fixed.Result σ)}

/-- The terminal postcondition refers to the exact output and persistent
    cells. The ledger equality does not assert anything about warm slots. -/
def Recorded (Q : Postcondition σ) (f : World.Frame) (o : Outcome) (r : DSL.Fixed.Result σ) :=
  ∃ t raw, o.exit = .returned raw ∧ (project o.pending f.owner).current = t.current ∧ Q r t raw

private theorem recorded {t : Storage.State} {raw : Bytes} {r : DSL.Fixed.Result σ}
    (ledger : o.pending.ledger = (patch j f.owner t).ledger) (exit : o.exit = .returned raw)
    (result : post r t raw) : Recorded post f o r := by
  refine ⟨t,raw,exit,?_,result⟩
  change o.pending.ledger.state.current f.owner = _
  simp only [ledger,patch,ite_true]

theorem Handles.scanBy {allowed : Request → Prop} (h : Handles j f held post obs prog (some o))
    (rule : Rule P j.ledger.code f.owner allowed) (requests : prog.Requests allowed) :
    ∃ vs, Scan P j.ledger.code f.owner o j obs vs ∧ Matches prog o vs (Recorded post f o) := by
  generalize he : some o = out at h
  induction h with
  | exhausted | denied => cases he; exact ⟨[],.done (by intro _ ok; contradiction),by intro ok; contradiction⟩
  | returned _ ledger result =>
    cases he
    exact ⟨[],.done (fun _ _ => Between.patched ledger), fun _ _ => ⟨_,rfl,recorded ledger rfl result⟩⟩
  | unsupported => contradiction
  | deep _ _ _ ih =>
    obtain ⟨vs,path,ok⟩ := ih (requests.2 _) he
    exact ⟨vs,path,.deep ok⟩
  | answered site fits actual _ _ ih =>
    have child := site.child fits
    obtain ⟨vs,path,ok⟩ := ih (requests.2 _) he
    refine ⟨_, .step ?_ child site.inputs actual
      (rule requests.1 child site.inputs actual) ?_,
      .cons (by simp [Visit.entryValue,site.view]) ok⟩
    · exact ⟨site.others,site.gates⟩
    rw [segment,site.view]
    apply path.rebase
    apply Between.static _ actual (child.static site.view)
    exact ⟨site.others,site.gates⟩

theorem Handles.scan (h : Handles j f held post obs prog (some o))
    (services : Services P roles codes) (pinned : pins j.ledger.code ns codes = true)
    (requests : prog.Requests (Routed roles ns)) :
    ∃ vs, Scan P j.ledger.code f.owner o j obs vs ∧ Matches prog o vs (Recorded post f o) :=
  h.scanBy (services.rule pinned) requests

theorem Handles.delivered (h : Handles j f held post obs prog (some o))
    (services : Services P roles codes) (pinned : pins j.ledger.code ns codes = true)
    (requests : prog.Requests (Routed roles ns)) :
    Delivered P j.ledger.code f.owner obs o.observed :=
  by
    obtain ⟨_,path,_⟩ := h.scan services pinned requests
    exact path.threaded.delivered

namespace Sequence

private theorem Sent.segment_eq {p : Process} {target : World.Address} {kind : Kind}
    (site : Sent j f obs req p target kind) (a : Outcome) :
    req.method.accepts req.args = true ∧
    segment req (kind.child p target req) a = kind.visits p target req a := by
  cases kind with
  | read =>
    exact ⟨site.site.1.2.1,by rw [segment,site.site.1.1]; rfl⟩
  | move =>
    obtain ⟨_,_,_,_,_,typed⟩ := site.site.2
    have ok := typed.typed
    simp only [Token.valid,Bool.and_eq_true,Bool.not_eq_true'] at ok
    exact ⟨ok.1.1.2,by rw [segment,ok.1.1.1.1]; rfl⟩

private theorem Sent.entryValue {p : Process} {target : World.Address} {kind : Kind}
    (site : Sent j f obs req p target kind) (a : Outcome) :
    Visit.entryValue ⟨req,kind.entry p target,kind.child p target req,a⟩ =
      (req,kind.reply a.exit) := by
  cases kind with
  | read => simp [Visit.entryValue,site.site.1.1,Kind.reply]
  | move =>
    obtain ⟨_,_,_,_,_,typed⟩ := site.site.2
    have ok := typed.typed
    simp only [Token.valid,Bool.and_eq_true,Bool.not_eq_true'] at ok
    simp [Visit.entryValue,ok.1.1.1.1,Kind.reply]

private theorem Sent.current {p : Process} {target : World.Address} {kind : Kind}
    (site : Sent j f obs req p target kind) : Between f.owner j (kind.entry p target) := by
  obtain ⟨_,_,_,_,point,_⟩ := site.before
  constructor
  · intro addr ne
    cases kind <;> change p.journal.ledger.state.current addr = _
    all_goals rw [point.ledger]; exact ite_eq_right ne
  intro addr ne
  cases kind <;> change p.journal.ledger.state.transient addr 0 = _
  all_goals simp [point.ledger,patch,base,writeTransient,ne]

private theorem Sent.resume {p : Process} {target : World.Address} {kind : Kind}
    (site : Sent j f obs req p target kind)
    (actual : World.Execution.run (kind.entry p target) (kind.child p target req) = some o) :
    Between f.owner o.pending (kind.after j f o) := by
  cases kind with
  | read => exact site.current.static actual rfl
  | move => exact ⟨fun _ _ => rfl,by intro addr ne; simp [Kind.after,writeTransient,ne]⟩

theorem Handles.scanBy {allowed : Request → Prop} {entry : State}
    (h : Handles entry f post j obs prog (some o))
    (rule : Rule P j.ledger.code f.owner allowed) (requests : prog.Requests allowed) :
    ∃ vs, Scan P j.ledger.code f.owner o j obs vs ∧ Matches prog o vs (Recorded post f o) := by
  generalize he : some o = out at h
  induction h with
  | exhausted | denied | explained => cases he; exact ⟨[],.done (by intro _ ok; contradiction),by intro ok; contradiction⟩
  | returned _ ledger _ result =>
    cases he
    exact ⟨[],.done (fun _ _ => Between.patched ledger), fun _ _ => ⟨_,rfl,recorded ledger rfl result⟩⟩
  | unsupported => contradiction
  | deep _ _ _ ih =>
    obtain ⟨vs,path,ok⟩ := ih rule (requests.2 _) he
    exact ⟨vs,path,.deep ok⟩
  | @answered _ _ _ _ _ _ _ childOut _ site fits actual _ _ ih =>
    have child := site.child fits
    obtain ⟨valid,eq⟩ := site.segment_eq childOut
    rw [site.images_after fits actual] at ih
    obtain ⟨vs,path,ok⟩ := ih rule (requests.2 _) he
    refine ⟨_,.step site.current child valid actual
      (rule requests.1 child valid actual) ?_,.cons (site.entryValue _) ok⟩
    rw [eq]
    exact path.rebase (site.resume actual)

theorem Handles.scan {entry : State}
    (h : Handles entry f post j obs prog (some o))
    (services : Services P roles codes) (pinned : pins j.ledger.code ns codes = true)
    (requests : prog.Requests (Routed roles ns)) :
    ∃ vs, Scan P j.ledger.code f.owner o j obs vs ∧ Matches prog o vs (Recorded post f o) :=
  h.scanBy (services.rule pinned) requests

theorem Handles.delivered {entry : State}
    (h : Handles entry f post j obs prog (some o))
    (services : Services P roles codes) (pinned : pins j.ledger.code ns codes = true)
    (requests : prog.Requests (Routed roles ns)) :
    Delivered P j.ledger.code f.owner obs o.observed :=
  by
    obtain ⟨_,path,_⟩ := h.scan services pinned requests
    exact path.threaded.delivered

end Sequence
end Hence.IR.Auto.FrameProof.Remote

namespace Hence.IR.Auto.Batch
open EVM DSL.Fixed FrameProof World.Execution

/-- The actual child selects the peer state. Representation of that state
    is an explicit condition, never inferred from the code map. -/
def Leaf.Profile.law {Scope : Type} (p : Leaf.Profile Scope) : Remote.EffectLaw :=
  fun caller req j f o => j.ledger.code f.codeAt = p.code ∧
    ∀ (scope : Scope) (s : DSL.State), p.repr scope s (project j f.owner) →
    ∃ ans : Leaf.Result, p.spec.admits req.method.name
      {sender := caller.val, args := req.args, read := s, static := f.readOnly} [] ans.1 ans.2 ∧
      Leaf.Summary (p.repr scope) (p.events (context j f) (project j f.owner)) p.output p.cap j f s ans o

theorem Leaf.Profile.Effects.service {Scope : Type} {p : Leaf.Profile Scope} {hs : List Header}
    (h : p.Effects hs) : Remote.Service p.law hs p.code := by
  intro images caller req j f o used child native installed valid ran
  refine ⟨by rw [child.imagesEq,installed],?_⟩
  intro scope s pre
  obtain ⟨_,ans,exec,admit,summary⟩ := h used child native installed valid scope s pre
  cases Option.some.inj (exec.symm.trans ran)
  exact ⟨ans,admit,summary⟩

namespace TokenPeer

def law (code : Bytes) : Remote.EffectLaw :=
  fun _ req j f o => j.ledger.code f.codeAt = code ∧
    ∃ m ∈ entries, req.method = interface m ∧ Token.Decodes m (World.Pure.input f) ∧
      Token.arguments m (World.Pure.input f) = req.args ∧
      ∀ keys s, DSL.Examples.Token.Reachable s → Token.Represents keys (project j f.owner) s →
        Token.Covers keys (World.Pure.input f) (context j f) m →
        Token.External.Summary keys s j f o ∧
          (req.method.view = false → o.exit.success = true → Token.External.Success keys s j f m o)

theorem Effects.service {hs : List Header} {code : Bytes}
    (h : Effects hs code) : Remote.Service (law code) hs code := by
  intro images caller req j f o used child native installed valid ran
  obtain ⟨m,mem,abi,check⟩ := h _ used
  obtain ⟨dec,args,all⟩ := check child native installed rfl valid
  refine ⟨by rw [child.imagesEq,installed],m,mem,abi,dec,args,?_⟩
  intro keys s live rep cover
  obtain ⟨_,exec,summary⟩ := all keys s live rep cover
  cases Option.some.inj (exec.symm.trans ran)
  exact summary

end TokenPeer

namespace Timed
open Coverage

variable {σ : Type} {init rt : Bytes} {plan : Plan} {ctor : Constructor σ}
    {encode targets : σ → List Nat} {inv : σ → Prop} {router : Bucket.Plan}
    {events : List Event} {ds : List (Endpoint σ)} {groups : List (Group σ)}
    {ready : σ → Storage.State → Prop} {roles : List (List Header)}
    {codes : List Bytes} {P : Remote.EffectLaw}

/-- Includes reverted and exceptional calls. Use totalWithRoles separately
    to discharge existence of an outcome for every supported input. -/
def BoundRoles (router : Bucket.Plan) (ds : List (Endpoint σ)) (groups : List (Group σ))
    (encode targets : σ → List Nat) (codes : List Bytes) (P : Remote.EffectLaw) :=
  ∀ ⦃j a f o b⦄, StrictStep router ds groups encode j a f o b →
    Remote.pins j.ledger.code (targets a) codes = true →
    Remote.Delivered P j.ledger.code f.owner [] o.observed

def ThreadedRoles (router : Bucket.Plan) (ds : List (Endpoint σ)) (groups : List (Group σ))
    (encode targets : σ → List Nat) (codes : List Bytes) (P : Remote.EffectLaw) :=
  ∀ ⦃j a f o b⦄, StrictStep router ds groups encode j a f o b →
    Remote.pins j.ledger.code (targets a) codes = true →
    Remote.Threaded P j.ledger.code f.owner o j []

/-- Successful dispatch and source replay over exactly the direct calls
whose states and outcomes occur in the peer ledger proof. -/
def Calls.Observed (ds : List (Endpoint σ)) (post : σ → Prop)
    (a : σ) (j : State) (f : World.Frame) (o : Outcome) (vs : List Calls.Visit) :=
  o.exit.success = true → ∃ d ∈ ds, Hit f d ∧ Allows f d ∧
    Remote.Matches (Remote.program d a j f) o vs (fun r =>
      o.exit = .returned (FrameProof.payload r.values) ∧
      post r.state)

theorem Calls.Observed.shapePost {post : σ → Prop} {a : σ} {j f o vs}
    (h : Calls.Observed ds post a j f o vs) (ordered : ∀ d ∈ ds, Dialogue.Ordered d)
    (ok : o.exit.success = true) :
    ∃ d ∈ ds, Hit f d ∧ Allows f d ∧ ∃ r,
      Dialogue.Shape (Remote.program d a j f) (vs.map Calls.Visit.entryValue) r ∧
      o.exit = .returned (FrameProof.payload r.values) ∧
      post r.state := by
  obtain ⟨d,mem,hit,allowed,run⟩ := h ok
  have strict : Dialogue.Strict (Remote.program d a j f) := ordered d mem a _ _
  obtain ⟨r,done,result⟩ := run ok strict
  exact ⟨d,mem,hit,allowed,r,strict.ordered done,result⟩

def Calls.Accepted (ds : List (Endpoint σ)) (encode : σ → List Nat)
    (a : σ) (j : State) (f : World.Frame) (o : Outcome) (vs : List Calls.Visit) :=
  Calls.Observed ds (fun z => Applied encode (project j f.owner) z (project o.pending f.owner)) a j f o vs

theorem Calls.Accepted.shapePost {a : σ} {j f o vs}
    (h : Calls.Accepted ds encode a j f o vs) (ordered : ∀ d ∈ ds, Dialogue.Ordered d)
    (ok : o.exit.success = true) :
    ∃ d ∈ ds, Hit f d ∧ Allows f d ∧ ∃ r,
      Dialogue.Shape (Remote.program d a j f) (vs.map Calls.Visit.entryValue) r ∧
      o.exit = .returned (FrameProof.payload r.values) ∧
      Applied encode (project j f.owner) r.state (project o.pending f.owner) :=
  Calls.Observed.shapePost h ordered ok

theorem Calls.Accepted.shape {a : σ} {j f o vs}
    (h : Calls.Accepted ds encode a j f o vs) (ordered : ∀ d ∈ ds, Dialogue.Ordered d)
    (ok : o.exit.success = true) :
    ∃ d ∈ ds, Hit f d ∧ Allows f d ∧ ∃ r,
      Dialogue.Shape (Remote.program d a j f) (vs.map Calls.Visit.entryValue) r := by
  obtain ⟨d,mem,hit,allowed,r,shape,_⟩ := h.shapePost ordered ok
  exact ⟨d,mem,hit,allowed,r,shape⟩

def ScanRoles (router : Bucket.Plan) (ds : List (Endpoint σ)) (groups : List (Group σ))
    (encode targets : σ → List Nat) (codes : List Bytes) (P : Remote.EffectLaw) :=
  ∀ ⦃j a f o b⦄, StrictStep router ds groups encode j a f o b →
    Remote.pins j.ledger.code (targets a) codes = true →
    ∃ vs, Calls.Scan P j.ledger.code f.owner o j [] vs ∧ Calls.Accepted ds encode a j f o vs

/-- Scan a classified invocation independently of its storage layout.
    Only a local commit may have a layout-specific overlay. -/
theorem scanClassifiedBy {j : State} {a : σ} {f : World.Frame} {o : Outcome} {post : σ → Prop}
    {allowed : DSL.Fixed.Request → Prop}
    (rule : Remote.Rule P j.ledger.code f.owner allowed)
    (routes : ∀ d ∈ ds, (Remote.program d a j f).Requests allowed)
    (classified : Classification router ds groups encode j a f)
    (actual : World.Execution.run j f = some o)
    (promote : ∀ z, Applied encode (project j f.owner) z (project o.pending f.owner) → post z)
    (localDone : ∀ d ∈ ds, Hit f d → Allows f d → ∀ r, Remote.program d a j f = .done r →
      o.exit.success = true → o.exit = .returned (FrameProof.payload r.values) ∧ post r.state) :
    ∃ vs, Calls.Scan P j.ledger.code f.owner o j [] vs ∧ Calls.Observed ds post a j f o vs := by
  have empty : ∀ {t exit cost need}, Charge j f t exit cost need →
      (exit.success = true → Calls.Observed ds post a j f o []) →
      ∃ vs, Calls.Scan P j.ledger.code f.owner o j [] vs ∧ Calls.Observed ds post a j f o vs := by
    intro t exit cost need bill admit
    rcases bill.current actual with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact ⟨[],.done (fun seen => False.elim (seen rfl)),by intro ok; contradiction⟩
    · exact ⟨[],.done (fun seen => False.elim (seen rfl)),fun ok => admit ok ok⟩
  cases classified with
  | busy _ bill | unknown _ _ bill | malformed _ _ _ _ bill => exact empty bill (by intro; contradiction)
  | @selected _ d mem hit allow g _ _ checked =>
    cases calls : g.mode.calls with
    | true =>
      have used := routes d mem
      generalize g.mode = mode at calls checked
      cases mode with
      | remote =>
        have receipt := Remote.PricedReceipt.receipt checked f.gas
        simp only [actual] at receipt
        obtain ⟨vs,path,replay⟩ := receipt.scanBy rule used
        refine ⟨vs,path,fun _ => ⟨d,mem,hit,allow,replay.imp ?_⟩⟩
        rintro r ⟨_,_,out,current,agrees⟩
        exact ⟨out.trans (congrArg World.Exit.returned agrees.2.1),promote _ (current.trans agrees.2.2.2.2)⟩
      | sequence =>
        have receipt := Remote.Sequence.PricedReceipt.receipt checked f.gas
        simp only [actual] at receipt
        obtain ⟨vs,path,replay⟩ := receipt.scanBy rule used
        refine ⟨vs,path,fun _ => ⟨d,mem,hit,allow,replay.imp ?_⟩⟩
        rintro r ⟨_,_,out,current,agrees⟩
        exact ⟨out.trans (congrArg World.Exit.returned agrees.2.1),promote _ (current.trans agrees.2.2.2)⟩
      | _ => contradiction
    | false =>
      have priced := checked.metered calls
      generalize eq : Remote.program d a j f = prog at priced
      cases priced with
      | returned r _ bill =>
        obtain ⟨_,_,charge⟩ := bill
        refine empty charge fun _ ok => ⟨d,mem,hit,allow,?_⟩
        rw [eq]
        exact fun _ _ => ⟨r,rfl,localDone d mem hit allow r eq ok⟩
      | rejected bill | explained _ bill =>
        obtain ⟨_,_,charge⟩ := bill
        exact empty charge (by intro; contradiction)
      | staticViolation _ _ fail =>
        cases Option.some.inj (actual.symm.trans fail)
        exact ⟨[],.done (fun seen => False.elim (seen rfl)),by intro ok; contradiction⟩

theorem scanClassified {j : State} {a : σ} {f : World.Frame} {o : Outcome} {post : σ → Prop}
    (routes : Routes roles targets ds) (services : Remote.Services P roles codes)
    (classified : Classification router ds groups encode j a f)
    (actual : World.Execution.run j f = some o)
    (pinned : Remote.pins j.ledger.code (targets a) codes = true)
    (promote : ∀ z, Applied encode (project j f.owner) z (project o.pending f.owner) → post z)
    (localDone : ∀ d ∈ ds, Hit f d → Allows f d → ∀ r, Remote.program d a j f = .done r →
      o.exit.success = true → o.exit = .returned (FrameProof.payload r.values) ∧ post r.state) :
    ∃ vs, Calls.Scan P j.ledger.code f.owner o j [] vs ∧ Calls.Observed ds post a j f o vs :=
  scanClassifiedBy (services.rule pinned) (fun d mem => routes d mem a _ _)
    classified actual promote localDone

theorem Certified.scanStep
    (_v : Certified init rt plan ctor encode inv router events ds groups ready)
    {j a f o b} (step : StrictStep router ds groups encode j a f o b)
    {allowed : DSL.Fixed.Request → Prop}
    (rule : Remote.Rule P j.ledger.code f.owner allowed)
    (routes : ∀ d ∈ ds, (Remote.program d a j f).Requests allowed) :
    ∃ vs, Calls.Scan P j.ledger.code f.owner o j [] vs ∧ Calls.Accepted ds encode a j f o vs := by
  apply scanClassifiedBy (post := fun z => Applied encode (project j f.owner) z (project o.pending f.owner))
    rule routes step.classified step.actual (fun _ h => h)
  intro d mem hit _ r eq ok
  cases step.step with
  | abort failed => rw [failed] at ok; contradiction
  | @commit e inDs selected _ _ tr ans path output change =>
    have same := _v.runtime.unique mem inDs (Eq.trans (Eq.symm hit) selected)
    rw [← same,eq] at path
    cases tr with
    | cons => contradiction
    | nil =>
      cases Option.some.inj path
      exact ⟨output,change⟩

theorem Certified.scanRoles
    (_v : Certified init rt plan ctor encode inv router events ds groups ready)
    (routes : Routes roles targets ds) (services : Remote.Services P roles codes) :
    ScanRoles router ds groups encode targets codes P := by
  intro j a f o b step pinned
  exact _v.scanStep step (services.rule pinned) (fun d mem => routes d mem a _ _)

theorem Certified.threadedRoles
    (_v : Certified init rt plan ctor encode inv router events ds groups ready)
    (routes : Routes roles targets ds) (services : Remote.Services P roles codes) :
    ThreadedRoles router ds groups encode targets codes P := by
  intro j a f o b step pinned
  obtain ⟨_,path,_⟩ := _v.scanRoles routes services step pinned
  exact path.threaded

theorem Certified.boundRoles
    (v : Certified init rt plan ctor encode inv router events ds groups ready)
    (routes : Routes roles targets ds) (services : Remote.Services P roles codes) :
    BoundRoles router ds groups encode targets codes P :=
  fun _ _ _ _ _ step pinned => (v.threadedRoles routes services step pinned).delivered

end Timed
end Hence.IR.Auto.Batch
