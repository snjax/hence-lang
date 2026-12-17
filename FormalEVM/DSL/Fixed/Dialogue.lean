import FormalEVM.DSL.Fixed.Read
import FormalEVM.DSL.Fixed.Send
import FormalEVM.DSL.Fixed.Trace

/-! Successful dialogues retain the exact sequence of requests, including read
values used to construct later calls. Local guards and checked arithmetic
remain in the continuation. No external state model is assumed here. -/
namespace FormalEVM.DSL.Fixed.Dialogue

variable {α β σ : Type} {req : Request} {k : Reply → Flow α}
  {flow : Flow α} {tr : Transcript} {x : α}

def Accepts (req : Request) (reply : Reply) : Prop :=
  if req.method.view then ∃ n, n < 2^256 ∧ reply = .returned [n]
  else reply = .returned [1]

/-- A rejected or malformed result cannot be ignored, even when the source
immediately continues with another request to a different provider. -/
inductive Strict : Flow α → Prop where
  | fail : Strict .fail
  | reason {msg} : Strict (.reason msg)
  | done {x : α} : Strict (.done x)
  | call {req : Request} {k : Reply → Flow α} (reject : ∀ r, ¬ Accepts req r → k r = .fail)
      (tail : ∀ r, Strict (k r)) : Strict (.call req k)

theorem Strict.stop (h : Strict (.call req k)) : k .reverted = .fail := by
  cases h with
  | call reject => exact reject _ (by simp [Accepts])

theorem Strict.next (h : Strict (.call req k)) (reply : Reply) : Strict (k reply) := by
  cases h with
  | call _ tail => exact tail reply

/-- Finite success specification. Each read contributes its own witness,
and each mutable call must acknowledge it with exactly one true word. -/
def Shape : Flow α → Transcript → α → Prop
  | .done value, steps, result => steps = [] ∧ value = result
  | .call q resume, steps, result =>
    ∃ response rest, Accepts q response ∧ steps = (q, response) :: rest ∧
      Shape (resume response) rest result
  | _, _, _ => False

theorem Strict.ordered (h : Strict flow) (ok : flow.replay tr = some (.success x)) :
    Shape flow tr x := by
  induction h generalizing tr with
  | fail | reason => cases tr <;> simp [Flow.replay] at ok
  | done =>
    cases tr with
    | nil => cases ok; exact ⟨rfl,rfl⟩
    | cons => contradiction
  | @call q resume reject _ ih =>
    obtain ⟨r,rest,rfl,success⟩ := Flow.required ok
    have valid : Accepts q r := by
      apply Classical.byContradiction
      intro bad
      rw [reject r bad] at success
      cases rest <;> simp [Flow.replay] at success
    exact ⟨r,rest,valid,rfl,ih r success⟩

theorem Shape.replay (h : Shape flow tr x) : flow.replay tr = some (.success x) := by
  induction flow generalizing tr with
  | fail | reason => contradiction
  | done => obtain ⟨rfl,rfl⟩ := h; rfl
  | call _ _ ih =>
    obtain ⟨r,_,_,rfl,rest⟩ := h
    simp only [Flow.replay, ↓reduceIte, ih r rest]

theorem Strict.bind {f : α → Flow β} (h : Strict flow)
    (next : ∀ y, Strict (f y)) : Strict (flow >>= f) := by
  induction h with
  | done => exact next _
  | @call q resume reject _ ih =>
    refine Strict.call (k := fun r => (resume r).bind f) (req := q) ?_ ih
    intro r bad
    rw [reject r bad]
    rfl
  | fail => exact .fail
  | reason => exact .reason

theorem Strict.sent (mutating : req.method.view = false) : Strict (send req) := by
  unfold send
  apply Strict.call
  · intro r bad
    simp [Accepts,mutating] at bad
    split <;> first | rfl | contradiction
  · intro r
    split <;> first | exact .done | exact .fail

theorem Strict.read {target name args fields} : Strict (readWord target name args fields) := by
  unfold readWord
  apply Strict.call
  · intro r bad
    split
    · split
      · exact False.elim (bad ⟨_,by assumption,rfl⟩)
      · rfl
    · rfl
  · intro r
    split
    · split <;> first | exact .done | exact .fail
    · exact .fail

theorem Strict.ret : Strict (pure x) := .done

theorem Strict.optional {v : Option α} : Strict (liftM v : Flow α) := by
  cases v
  · exact .fail
  · exact .done

theorem Strict.guard {p : Prop} [Decidable p] : Strict (require p) := by
  unfold require
  split
  · exact .done
  · exact .fail

theorem Strict.typedGuard {p : Prop} [Decidable p] {decl : ErrorDecl} {values : List Nat} :
    Strict (requireOr p decl values) :=
  requireOr_cases (P := Strict) (fun _ => .done) .fail (fun _ => .reason)

theorem Strict.insist {p : Prop} [Decidable p] {m : String} :
    Strict (DSL.Fixed.insist p m) := by
  unfold DSL.Fixed.insist
  split
  · exact .done
  · exact .reason

theorem Strict.branch {p : Prop} [Decidable p] {a b : Flow α}
    (yes : Strict a) (no : Strict b) : Strict (if p then a else b) := by
  split <;> assumption

def Ordered (d : Endpoint σ) := ∀ s c xs, Strict (d.admit s c xs)

theorem Ordered.action {name : String} {ts : List Field} {f : σ → Context → Args ts (Flow (Result σ))}
    (safe : ∀ s c, Inputs Strict ts (f s c)) : Ordered (DSL.Fixed.action name ts f) := by
  intro s c xs
  unfold Endpoint.admit
  split
  next valid => exact (safe s c).applied valid
  · exact .fail

theorem Ordered.ackAction {name : String} {ts : List Field}
    {f : σ → Context → Args ts (Flow (Result σ))}
    (safe : ∀ s c, Inputs Strict ts (f s c)) : Ordered (DSL.Fixed.ackAction name ts f) := by
  intro s c xs
  unfold Endpoint.admit
  split
  next valid => exact Strict.bind ((safe s c).applied valid) fun _ => .done
  · exact .fail

theorem Ordered.query {name : String} {ts : List Field} {out : Atom}
    {f : σ → Context → Args ts (Flow Nat)}
    (safe : ∀ s c, Inputs Strict ts (f s c)) : Ordered (DSL.Fixed.query name ts out f) := by
  intro s c xs
  unfold Endpoint.admit
  split
  next valid =>
    exact Strict.bind ((safe s c).applied valid) fun _ => Strict.bind .guard fun _ => .done
  · exact .fail

macro "verify_dialogue" : tactic =>
  `(tactic| (
    first | refine Ordered.action ?_ | refine Ordered.ackAction ?_ | refine Ordered.query ?_
    simp only [Inputs, Field.Legal, Atom.Legal, transfer, transferFrom, unchanged]
    intros
    repeat' first
      | (with_reducible refine Strict.bind ?_ (fun _ => ?_))
      | (with_reducible refine Strict.sent ?_; rfl)
      | (with_reducible exact Strict.read)
      | (with_reducible exact Strict.guard)
      | (with_reducible exact Strict.insist)
      | (with_reducible exact Strict.typedGuard)
      | (with_reducible exact Strict.optional)
      | (with_reducible exact Strict.ret)
      | (with_reducible exact Strict.done)
      | (with_reducible exact Strict.fail)
      | (with_reducible exact Strict.reason)
      | (with_reducible refine Strict.branch ?_ ?_)))

macro "verify_dialogues " table:ident : tactic =>
  `(tactic| (
    simp only [$table:ident, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' first | apply And.intro | verify_dialogue))

end FormalEVM.DSL.Fixed.Dialogue
