import Hence.Core.Theory.Run
import Hence.Core.Spec.Replay

/-!
A recorded story is a life of the contract. The search writes a trace down as data. `Story.good` checks it with
numbers, and `Story.life` makes from an accepted one the `Life` that theorems about a protocol speak of. So a statement
about all lives that is false for this one is refuted, and nobody has to trust the search.

Others can call while a call waits for them (`during`), and their calls stand in the entry of that call. Two kinds of traces are
refused: those where a third one changes the state while such an inner call waits itself, and those that `Record.play` cannot follow,
see Replay.lean.
-/
namespace Hence.Core.Refute
open Spec

instance (c : Ctx) : Decidable c.Real :=
  decidable_of_iff (c.sender < 2^160 ∧ c.self < 2^160 ∧ c.value < 2^256 ∧ c.balance < 2^256 ∧ c.time < 2^256 ∧ c.value ≤ c.balance)
    ⟨fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩,fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩⟩

def act (x : Heard) : Act := ⟨x.request,x.reply,x.window.map fun w => w.1.state,x.store.state⟩

/-- Nobody has changed the state during the call. -/
def quiet (x : Heard) : Bool := x.window.all fun w => w.1.same x.store

theorem follows_nil {f : Flow} {r : Result} (h : f.Follows [] r) : f = r.flow := by cases f <;> exact h

theorem follows_succeeds {p : Core.Spec} {me now : Nat} {l : Store} {vs : List Nat} {logs : List Log} :
    ∀ {xs : List Heard} {f : Flow}, f.Follows xs (.done l vs logs) → xs.all quiet = true →
      Succeeds p me now f (xs.map act) [] ⟨l.state,vs,logs⟩
  | [], f, h, _ => by
    rw [follows_nil h]; exact .done _
  | x :: xs, .call q w k, ⟨a,b,h⟩, still => by
    simp only [List.all_cons,Bool.and_eq_true] at still
    have rest := follows_succeeds (p := p) (me := me) (now := now) h still.2
    obtain ⟨request,window,reply,store⟩ := x
    cases a
    cases window with
    | none => cases b; exact .shut _ _ rest
    | some seen =>
      cases b
      have same : seen.1.state = store.state := Store.same_sound still.1
      refine .window (xs := []) _ ?_ rest
      rw [← same]; exact .none _ _ _
  | _ :: _, .done _, h, _ | _ :: _, .fail _, h, _ | _ :: _, .stuck, h, _ => by cases h

/-- One call: who calls what in which state, and what comes out. -/
structure Step where
  ctx : Ctx
  input : Input
  store : Store
  choices : List (Option Nat) := []
  calls : List Heard := []
  after : Store
  values : List Nat := []
  logs : List Log := []

/-- One transaction. -/
structure Entry extends Step where
  /-- What others called while this call was waiting: a list for each of its calls to others, as far as somebody used them. -/
  inside : List (List Step) := []

namespace Step
def outcome (e : Step) : Outcome := ⟨e.after.state,e.values,e.logs⟩
def entered (e : Step) : Entered := {ctx := e.ctx, input := e.input, acts := e.calls.map act, result := e.outcome}
def record (d : Door) (e : Step) : Record := ⟨d,e.ctx,e.store,e.choices,e.calls,.done e.after e.values e.logs⟩
end Step

/-- `e` is the call that the contract `p` at `me` asks itself for by `x`, and `x` has what it reads of the results. -/
def itself (p : Core.Spec) (x : Heard) (e : Step) : Bool :=
  x.request.seen p = e.input && x.request.paid = e.ctx.value && x.reply = x.request.hears (declares p e.input) e.values

/-- No call comes in that nobody makes. If the contract calls itself, exactly this call comes in, and no other one stands beside it. This is more
    than `Meanwhile` demands, so that a counterexample is one on the chain too. -/
def sincere (p : Core.Spec) (me : Nat) (x : Heard) (es : List Step) : Bool :=
  if x.request.to = some me then match es with
    | [e] => e.ctx.sender = me && itself p x e
    | _ => false
  else es.all (·.ctx.sender ≠ me)

/-- These calls of the open methods `ms` lead from one state to the other, all in the block at time `now`, while the contract waits for the
answer to `q`. While they wait themselves nobody changes the state. -/
def between (p : Core.Spec) (me now : Nat) (q : Request) (ms : List String) : Store → List Step → Store → Bool
  | s, [], t => s.same t
  | s, e :: es, t => e.ctx.Real && e.ctx.self == me && e.ctx.time == now && (e.ctx.sender ≠ me || (q.to = some me && q.seen p = e.input)) && s.same e.store && e.calls.all quiet &&
      (e.record (.reenter (some (e.store,ms)) e.input)).replays p && between p me now q ms e.after es t

theorem between_sound {p : Core.Spec} {me now : Nat} {q : Request} {ms : List String} : ∀ {es : List Step} {s t : Store},
    between p me now q ms s es t = true → Meanwhile p me now q (some ms) s.state (es.map Step.entered) t.state
  | [], s, t, h => by rw [Store.same_sound h]; exact .none _ _ _
  | e :: es, s, t, h => by
    simp only [between,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨real,self⟩,time⟩,mine⟩,same⟩,still⟩,runs⟩,rest⟩ := h
    rw [Store.same_sound same]
    exact .call (xs := []) e.ctx e.input real self time (fun own => mine.resolve_left fun no => no own) (follows_succeeds (replays_sound runs) still) (between_sound rest)

/-- Each call to others is answered in the state that the calls in the list for it have left. -/
def answered (p : Core.Spec) (me now : Nat) : List Heard → List (List Step) → Bool
  | [], ins => ins.isEmpty
  | x :: xs, ins =>
    sincere p me x (ins.headD []) && (match x.window with
      | none => (ins.headD []).isEmpty
      | some (l,ms) => between p me now x.request ms l (ins.headD []) x.store) && answered p me now xs ins.tail

theorem answered_succeeds {p : Core.Spec} {me now : Nat} {l : Store} {vs : List Nat} {logs : List Log} :
    ∀ {xs : List Heard} {ins : List (List Step)} {f : Flow}, f.Follows xs (.done l vs logs) → answered p me now xs ins = true →
      Succeeds p me now f (xs.map act) (ins.flatten.map Step.entered) ⟨l.state,vs,logs⟩
  | [], ins, f, h, no => by
    simp only [answered,List.isEmpty_iff] at no
    subst no; rw [follows_nil h]; exact .done _
  | x :: xs, ins, .call q w k, ⟨a,b,h⟩, ok => by
    simp only [answered,Bool.and_eq_true] at ok
    have ok := And.intro ok.1.2 ok.2
    have rest := answered_succeeds h ok.2
    have parts : ins.flatten.map Step.entered = (ins.headD []).map Step.entered ++ ins.tail.flatten.map Step.entered := by
      cases ins <;> simp
    rw [parts]
    obtain ⟨request,window,reply,store⟩ := x
    cases a
    cases window with
    | none =>
      cases b
      have none_ : ins.headD [] = [] := List.isEmpty_iff.mp ok.1
      rw [none_]; exact .shut _ _ rest
    | some seen => cases b; exact .window _ (between_sound ok.1) rest
  | _ :: _, _, .done _, h, _ | _ :: _, _, .fail _, h, _ | _ :: _, _, .stuck, h, _ => by cases h

namespace Entry
def record (e : Entry) : Record := e.toStep.record (.enter e.input)
def outcome (e : Entry) : Outcome := e.toStep.outcome
def call (e : Entry) : Call := {e.toStep.entered with inside := e.inside.flatten.map Step.entered}

/-- The entry starts from this state and is a run of the specification. -/
def good (p : Core.Spec) (me : Nat) (before : Store) (e : Entry) : Bool :=
  e.ctx.Real && e.ctx.self == me && e.ctx.sender ≠ me && before.same e.store && answered p me e.ctx.time e.calls e.inside && e.record.replays p

theorem fits {p : Core.Spec} {me : Nat} {before : Store} {e : Entry} (h : e.good p me before = true) :
    e.call.Fits p me before.state := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨real,self⟩,stranger⟩,same⟩,ok⟩,runs⟩ := h
  refine ⟨real,self,stranger,?_⟩
  rw [Store.same_sound same]
  exact answered_succeeds (replays_sound runs) ok
end Entry

/-- Everybody who calls in this transaction. -/
def Entry.senders (e : Entry) : List Nat := e.ctx.sender :: e.inside.flatten.map (·.ctx.sender)

/-- The contracts that this transaction has created, with their names in the source. -/
def Entry.children (e : Entry) : List (Nat × String) := (e.calls ++ e.inside.flatten.flatMap (·.calls)).filterMap fun x =>
  match x.request, x.reply with
  | .create name .., .returned [a] => some (a,name)
  | _, _ => none

structure Story where
  creator : Ctx
  args : List Nat
  choices : List (Option Nat) := []
  first : Store
  values : List Nat := []
  logs : List Log := []
  entries : List Entry

namespace Story
def birth (t : Story) : Record := ⟨.create t.args,t.creator,[],t.choices,[],.done t.first t.values t.logs⟩

def follows (p : Core.Spec) (me : Nat) : Store → List Entry → Bool
  | _, [] => true
  | s, e :: es => e.good p me s && follows p me e.after es

def last : Store → List Entry → Store
  | s, [] => s
  | _, e :: es => last e.after es

theorem run {p : Core.Spec} {me : Nat} : ∀ {es : List Entry} {s : Store}, follows p me s es = true →
    Run p me s.state (es.map Entry.call) (last s es).state
  | [], s, _ => .nil _
  | e :: es, s, h => by
    simp only [follows,Bool.and_eq_true] at h
    exact .cons (Entry.fits h.1) (run h.2)

instance (n : Nat) (cs : List Call) : Decidable (Forward n cs) := inferInstanceAs (Decidable (List.Pairwise ..))

def good (p : Core.Spec) (t : Story) : Bool :=
  t.creator.Real && accepts p.creation.inputs t.args && t.birth.replays p && follows p t.creator.self t.first t.entries &&
    decide (Forward t.creator.time (t.entries.map Entry.call))

/-- The life that an accepted trace describes. -/
def life {p : Core.Spec} (t : Story) (h : t.good p = true) : Life p where
  me := t.creator.self
  creator := t.creator
  args := t.args
  first := ⟨t.first.state,t.values,t.logs⟩
  born := by
    simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
    refine ⟨h.1.1.1.1,rfl,h.1.1.1.2,?_⟩
    have runs : p.create t.creator t.args = _ := follows_nil (replays_sound h.1.1.2)
    rw [runs]; exact rfl
  calls := t.entries.map Entry.call
  state := (last t.first t.entries).state
  run := by
    simp only [good,Bool.and_eq_true] at h
    exact run h.1.2
  ordered := by
    simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.2
end Story

/-- A statement about all lives is false if it is false for one. -/
theorem refuted {p : Core.Spec} {Q : Life p → Prop} (t : Story) (h : t.good p = true) (no : ¬ Q (t.life h)) : ¬ ∀ l, Q l :=
  fun all => no (all _)

end Hence.Core.Refute
