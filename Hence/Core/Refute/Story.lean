import Hence.Core.Theory.Run
import Hence.Core.Spec.Replay

/-!
A recorded story is a life of the contract. The search writes a trace down as data. `Story.good` checks it with
numbers, and `Story.life` makes from an accepted one the `Life` that theorems about a protocol speak of. So a statement
about all lives that is false for this one is refuted, and nobody has to trust the search.

Two kinds of traces are refused: those where others change the state while a call is waiting for them, and those that
`Record.play` cannot follow, see Replay.lean.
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
      rw [← same]; exact .none _ _
  | _ :: _, .done _, h, _ | _ :: _, .fail _, h, _ | _ :: _, .stuck, h, _ => by cases h

/-- One transaction: who calls what in which state, and what comes out. -/
structure Entry where
  ctx : Ctx
  input : Input
  store : Store
  choices : List (Option Nat) := []
  calls : List Heard := []
  after : Store
  values : List Nat := []
  logs : List Log := []

namespace Entry
def record (e : Entry) : Record := ⟨.enter e.input,e.ctx,e.store,e.choices,e.calls,.done e.after e.values e.logs⟩
def outcome (e : Entry) : Outcome := ⟨e.after.state,e.values,e.logs⟩
def call (e : Entry) : Call := {ctx := e.ctx, input := e.input, acts := e.calls.map act, result := e.outcome}

/-- The entry starts from this state and is a run of the specification. -/
def good (p : Core.Spec) (me : Nat) (before : Store) (e : Entry) : Bool :=
  e.ctx.Real && e.ctx.self == me && before.same e.store && e.calls.all quiet && e.record.replays p

theorem fits {p : Core.Spec} {me : Nat} {before : Store} {e : Entry} (h : e.good p me before = true) :
    e.call.Fits p me before.state := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨real,self⟩,same⟩,still⟩,runs⟩ := h
  refine ⟨real,self,?_⟩
  rw [Store.same_sound same]
  exact follows_succeeds (replays_sound runs) still
end Entry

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

def good (p : Core.Spec) (t : Story) : Bool :=
  t.creator.Real && accepts p.creation.inputs t.args && t.birth.replays p && follows p t.creator.self t.first t.entries

/-- The life that an accepted trace describes. -/
def life {p : Core.Spec} (t : Story) (h : t.good p = true) : Life p where
  me := t.creator.self
  creator := t.creator
  args := t.args
  first := ⟨t.first.state,t.values,t.logs⟩
  born := by
    simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
    refine ⟨h.1.1.1,rfl,h.1.1.2,?_⟩
    have runs : p.create t.creator t.args = _ := follows_nil (replays_sound h.1.2)
    rw [runs]; exact rfl
  calls := t.entries.map Entry.call
  state := (last t.first t.entries).state
  run := by
    simp only [good,Bool.and_eq_true] at h
    exact run h.2
end Story

/-- A statement about all lives is false if it is false for one. -/
theorem refuted {p : Core.Spec} {Q : Life p → Prop} (t : Story) (h : t.good p = true) (no : ¬ Q (t.life h)) : ¬ ∀ l, Q l :=
  fun all => no (all _)

end Hence.Core.Refute
