import Hence.DSL.Fixed.StrictReads
import Hence.DSL.Fixed.Normalize

/-! Structural coverage for mixed one-word calls. An ordinary source error
is allowed. A refused child must immediately fail. A successful write resumes
with one true word. A read can return any natural, including an oversized
word. Widths used by the next call must follow from the source. -/
namespace Hence.DSL.Fixed
variable {α β σ : Type} {P : Request → Prop}

def Flow.StrictCalls (P : Request → Prop) : Flow α → Prop
  | .done _ | .fail | .reason _ => True
  | .call q k => P q ∧ q.method.accepts q.args = true ∧ k .reverted = .fail ∧
      ∀ n : Nat, q.method.view = true ∨ n = 1 → Flow.StrictCalls P (k (.returned [n]))

namespace Flow.StrictCalls
theorem bind {m : Flow α} {k : α → Flow β} (first : m.StrictCalls P)
    (next : ∀ x, (k x).StrictCalls P) : (m >>= k).StrictCalls P := by
  induction m with
  | done x => exact next x
  | call q resume ih =>
    obtain ⟨policy,valid,halt,safe⟩ := first
    refine ⟨policy,valid,?_,fun n h => ih _ (safe n h)⟩
    change (resume .reverted >>= k) = .fail
    rw [halt]
    rfl
  | fail | reason => trivial

/-- Keep the successful producer equation in scope. This lets the arithmetic
checker follow only the values consumed by a later call. -/
theorem optionBind {v : Option α} {k : α → Flow β}
    (next : ∀ x, v = some x → (k x).StrictCalls P) :
    Flow.StrictCalls P ((liftM v : Flow α) >>= k) := by
  cases v with
  | none => trivial
  | some x => exact next x rfl

theorem indexBind {i : Int} {n : Nat} {k : Nat → Flow β}
    (next : ∀ x, x < n → (k x).StrictCalls P) :
    Flow.StrictCalls P ((liftM (index i n) : Flow Nat) >>= k) :=
  optionBind fun _ h => next _ (index_iff.mp h).2

theorem call {q : Request} {k : Reply → Flow α}
    (p : P q) (valid : q.method.accepts q.args = true)
    (halt : k .reverted = .fail)
    (next : ∀ n : Nat, q.method.view = true ∨ n = 1 → (k (.returned [n])).StrictCalls P) :
    Flow.StrictCalls P (.call q k) := ⟨p,valid,halt,next⟩
theorem done {x : α} : Flow.StrictCalls P (.done x) := trivial
theorem fail : Flow.StrictCalls P (.fail : Flow α) := trivial
theorem reason {m : Reason} : Flow.StrictCalls P (.reason m : Flow α) := trivial
theorem ret {x : α} : Flow.StrictCalls P (pure x) := trivial
theorem optional {v : Option α} : Flow.StrictCalls P (liftM v : Flow α) := by
  cases v <;> trivial
theorem required {p : Prop} [Decidable p] : Flow.StrictCalls P (require p) := by
  unfold require; split <;> trivial
theorem insist {p : Prop} [Decidable p] {m : String} :
    Flow.StrictCalls P (Fixed.insist p m) := by unfold Fixed.insist; split <;> trivial
theorem branch {b : Prop} [Decidable b] {x y : Flow α}
    (yes : b → x.StrictCalls P) (no : ¬b → y.StrictCalls P) :
    (if b then x else y).StrictCalls P := by
  split
  · exact yes ‹_›
  · exact no ‹_›

theorem assoc {α β γ : Type} {m : Flow α} {f : α → Flow β} {k : β → Flow γ}
    {P : Request → Prop} (chain : Flow.StrictCalls P (m >>= fun x => f x >>= k)) :
    Flow.StrictCalls P ((m >>= f) >>= k) := by
  change Flow.StrictCalls P (Flow.bind (Flow.bind m f) k)
  rw [Normalize.bindAssoc]; exact chain

/-- These are the two reply conventions supported by the linked forecast. -/
def readWord (q : Request) : Flow Nat :=
  .call q fun
    | .returned [n] => if n < 2^256 then .done n else .fail
    | _ => .fail

def ack (q : Request) (empty : Bool) : Flow Unit :=
  .call q fun
    | .returned [1] => .done ()
    | .returned [] => if empty then .done () else .fail
    | _ => .fail

theorem readBind {P : Request → Prop} {q : Request} {k : Nat → Flow α}
    (p : P q) (a : q.method.accepts q.args = true)
    (next : ∀ n, n < 2^256 → (k n).StrictCalls P) :
    Flow.StrictCalls P (readWord q >>= k) := by
  refine ⟨p,a,rfl,fun n _ => ?_⟩
  change Flow.StrictCalls P ((if n < 2^256 then Flow.done n else .fail) >>= k)
  split
  · exact next n ‹_›
  · trivial

theorem acknowledged {P : Request → Prop} {q : Request} {mode : Bool}
    (p : P q) (a : q.method.accepts q.args = true) (m : q.method.view = false) :
    Flow.StrictCalls P (ack q mode) := by
  refine ⟨p,a,rfl,fun n v => ?_⟩
  rw [v.resolve_left (by simp [m])]
  trivial

theorem read {P : Request → Prop} {q : Request}
    (p : P q) (a : q.method.accepts q.args = true) :
    Flow.StrictCalls P (readWord q) := by
  refine ⟨p,a,rfl,fun n _ => ?_⟩
  change Flow.StrictCalls P (if n < 2^256 then Flow.done n else .fail)
  split <;> trivial

end Flow.StrictCalls

def Endpoint.StrictCalls (policy : σ → Context → Request → Prop) (d : Endpoint σ) :=
  ∀ s c, c.sender < 2^160 → c.self < 2^160 →
    ∀ xs, (d.admit s c xs).StrictCalls (policy s c)

namespace Endpoint.StrictCalls
variable {policy : σ → Context → Request → Prop} {name : String} {ts : List Field}
theorem action {f : σ → Context → Args ts (Flow (Result σ))}
    (safe : ∀ s c, c.sender < 2^160 → c.self < 2^160 →
      Inputs (Flow.StrictCalls (policy s c)) ts (f s c)) :
    Endpoint.StrictCalls policy (action name ts f) := by
  intro s c sender self xs
  unfold Endpoint.admit
  split
  next valid => exact (safe s c sender self).applied valid
  · trivial

theorem ackAction {f : σ → Context → Args ts (Flow (Result σ))}
    (safe : ∀ s c, c.sender < 2^160 → c.self < 2^160 →
      Inputs (Flow.StrictCalls (policy s c)) ts (f s c)) :
    Endpoint.StrictCalls policy (ackAction name ts f) := by
  intro s c sender self xs
  unfold Endpoint.admit
  split
  next valid =>
    apply Flow.StrictCalls.bind ((safe s c sender self).applied valid)
    exact fun _ => trivial
  · trivial

end Endpoint.StrictCalls

/-- Check every reachable call in an action. Helper rules match the exact
read and acknowledgement continuations. The supplied fallback can handle
a different source wrapper by proving its own StrictCalls lemma. -/
macro "verify_strict_calls " "[" defs:ident,* "]" " using " custom:tactic : tactic =>
  `(tactic| (
    first
      | refine Endpoint.StrictCalls.action ?_
      | refine Endpoint.StrictCalls.ackAction ?_
    intro s c sender self
    simp only [Inputs, Field.Legal, Atom.Legal, $[$defs:ident],*]
    intros
    repeat' first
      | (with_reducible refine Flow.StrictCalls.indexBind ?_; intro _ _)
      | (with_reducible refine Flow.StrictCalls.optionBind ?_; intro _ _)
      | (with_reducible refine Flow.StrictCalls.assoc ?_)
      | (with_reducible refine Flow.StrictCalls.readBind ?_ ?_ (fun _ _ => ?_))
      | (with_reducible refine Flow.StrictCalls.acknowledged ?_ ?_ rfl)
      | (with_reducible refine Flow.StrictCalls.read ?_ ?_)
      | $custom:tactic
      | (with_reducible refine Flow.StrictCalls.bind ?_ (fun _ => ?_))
      | (with_reducible exact Flow.StrictCalls.ret)
      | (with_reducible exact Flow.StrictCalls.done)
      | (with_reducible exact Flow.StrictCalls.fail)
      | (with_reducible exact Flow.StrictCalls.reason)
      | (with_reducible exact Flow.StrictCalls.required)
      | (with_reducible exact Flow.StrictCalls.insist)
      | (with_reducible exact Flow.StrictCalls.optional)
      | (with_reducible refine Flow.StrictCalls.branch ?_ ?_ <;> intro)
      | (with_reducible rfl)
      | dsimp only
    all_goals repeat' first
      | (refine Flow.StrictReads.argument ?_ ?_)
      | rfl
      | (refine decide_eq_true ?_)
  ))

macro "verify_strict_calls " "[" defs:ident,* "]" : tactic =>
  `(tactic| verify_strict_calls [$[$defs:ident],*] using fail)

end Hence.DSL.Fixed
