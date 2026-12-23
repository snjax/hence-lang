import Hence.DSL.Fixed.Preservation

/-!
Check the complete input domain of a single-word read forecast. The reader
may return a word or refuse. It never returns a malformed reply, and a
refusal must end in an empty failure. This is separate from Flow.Requests,
which quantifies over *all* replies but permits recovery and typed errors.
-/
namespace Hence.DSL.Fixed

variable {α β σ : Type} {P : Request → Prop}

/-- The policy can constrain both the peer and the arguments used to
query it. No word produced by a reader is assumed to fit in an ABI word. -/
def Flow.StrictReads (P : Request → Prop) : Flow α → Prop
  | .done _ | .fail => True
  | .reason _ => False
  | .call q k => P q ∧ q.method.view = true ∧ q.method.accepts q.args = true ∧
      k .reverted = .fail ∧ ∀ n, Flow.StrictReads P (k (.returned [n]))

namespace Flow.StrictReads
theorem bind {m : Flow α} {k : α → Flow β} (first : m.StrictReads P)
    (next : ∀ x, (k x).StrictReads P) : (m >>= k).StrictReads P := by
  induction m with
  | done x => exact next x
  | call q resume ih =>
    obtain ⟨policy,viewing,valid,halt,safe⟩ := first
    refine ⟨policy,viewing,valid,?_,fun n => ih _ (safe n)⟩
    change (resume .reverted >>= k) = .fail
    rw [halt]
    rfl
  | fail => trivial
  | reason => exact first

theorem ret {x : α} : Flow.StrictReads P (pure x) := trivial
theorem done {x : α} : Flow.StrictReads P (.done x) := trivial
theorem fail : Flow.StrictReads P (.fail : Flow α) := trivial

theorem call {q : Request} {k : Reply → Flow α} (p : P q)
    (viewing : q.method.view = true) (valid : q.method.accepts q.args = true)
    (halt : k .reverted = .fail)
    (next : ∀ n, (k (.returned [n])).StrictReads P) :
    Flow.StrictReads P (.call q k) := ⟨p,viewing,valid,halt,next⟩

theorem branch {b : Prop} [Decidable b] {x y : Flow α}
    (yes : b → x.StrictReads P) (no : ¬b → y.StrictReads P) :
    (if b then x else y).StrictReads P := by
  split
  · exact yes ‹_›
  · exact no ‹_›

theorem optional {v : Option α} : Flow.StrictReads P (liftM v : Flow α) := by
  cases v <;> trivial

theorem required {p : Prop} [Decidable p] : Flow.StrictReads P (require p) := by
  unfold require; split <;> trivial

theorem requireBind {p : Prop} [Decidable p] {k : Unit → Flow α}
    (next : p → (k ()).StrictReads P) : Flow.StrictReads P (require p >>= k) := by
  unfold require
  split
  · exact next ‹_›
  · trivial

theorem indexBind {i : Int} {n : Nat} {k : Nat → Flow α}
    (next : ∀ x, x < n → (k x).StrictReads P) :
    Flow.StrictReads P ((liftM (index i n) : Flow Nat) >>= k) := by
  cases h : index i n with
  | none => trivial
  | some x => exact next x (index_iff.mp h).2

/-- Validate a request argument against a named header by reducing only
the corresponding ABI atom. This also works for private header aliases. -/
theorem argument {x : Nat} {xs : List Nat} {a : Atom} {ts : List Atom}
    (head : a.accepts x = true) (tail : accepts ts xs = true) :
    accepts (a :: ts) (x :: xs) = true := Bool.and_eq_true_iff.mpr ⟨head,tail⟩

end Flow.StrictReads

/-- Verify the declared entry on every argument list and ordinary address
context. ABI rejection produces a failed flow before invoking the body. -/
def Endpoint.StrictReads (policy : σ → Context → Request → Prop) (d : Endpoint σ) :=
  ∀ s c, c.sender < 2^160 → c.self < 2^160 →
    ∀ xs, (d.admit s c xs).StrictReads (policy s c)

namespace Endpoint.StrictReads

variable {policy : σ → Context → Request → Prop} {name : String}
  {ts : List Field}

theorem action {f : σ → Context → Args ts (Flow (Result σ))}
    (safe : ∀ s c, c.sender < 2^160 → c.self < 2^160 →
      Inputs (Flow.StrictReads (policy s c)) ts (f s c)) :
    Endpoint.StrictReads policy (action name ts f) := by
  intro s c sender self xs
  unfold Endpoint.admit
  split
  next valid => exact (safe s c sender self).applied valid
  · trivial

theorem ackAction {f : σ → Context → Args ts (Flow (Result σ))}
    (safe : ∀ s c, c.sender < 2^160 → c.self < 2^160 →
      Inputs (Flow.StrictReads (policy s c)) ts (f s c)) :
    Endpoint.StrictReads policy (ackAction name ts f) := by
  intro s c sender self xs
  unfold Endpoint.admit
  split
  next valid =>
    apply Flow.StrictReads.bind ((safe s c sender self).applied valid)
    exact fun _ => trivial
  · trivial

theorem query {out : Atom} {f : σ → Context → Args ts (Flow Nat)}
    (safe : ∀ s c, c.sender < 2^160 → c.self < 2^160 →
      Inputs (Flow.StrictReads (policy s c)) ts (f s c)) :
    Endpoint.StrictReads policy (query name ts out f) := by
  intro s c sender self xs
  unfold Endpoint.admit
  split
  next valid =>
    apply Flow.StrictReads.bind ((safe s c sender self).applied valid)
    intro value
    exact Flow.StrictReads.requireBind (fun _ => Flow.StrictReads.ret)
  · trivial

end Endpoint.StrictReads

/-- Verify a source row, including any curried ABI arguments. Pass declarations
of helpers to expose calls. Leave arithmetic in Option opaque. -/
macro "verify_strict_reads_using " "[" defs:ident,* "]" " with " solveMore:tactic : tactic =>
  `(tactic| (
    first
      | refine Endpoint.StrictReads.query ?_
      | refine Endpoint.StrictReads.action ?_
      | refine Endpoint.StrictReads.ackAction ?_
    intro s c sender self
    simp only [Inputs, Field.Legal, Atom.Legal, $[$defs:ident],*]
    intros
    repeat' first
      | (with_reducible refine Flow.StrictReads.requireBind ?_; intro)
      | (with_reducible refine Flow.StrictReads.indexBind ?_; intro _ _)
      | (with_reducible refine Flow.StrictReads.bind ?_ (fun _ => ?_))
      | (with_reducible refine Flow.StrictReads.call ?_ ?_ ?_ ?_ (fun _ => ?_))
      | (with_reducible exact Flow.StrictReads.ret)
      | (with_reducible exact Flow.StrictReads.done)
      | (with_reducible exact Flow.StrictReads.fail)
      | (with_reducible exact Flow.StrictReads.required)
      | (with_reducible exact Flow.StrictReads.optional)
      | (with_reducible refine Flow.StrictReads.branch ?_ ?_ <;> intro)
      | rfl
      | dsimp only
      | (refine Flow.StrictReads.argument ?_ ?_; · exact decide_eq_true (by assumption))
    all_goals try simp only [$[$defs:ident],*, Header.accepts, Header.layout,
      List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.append_nil,
      Field.layout, accepts, Atom.accepts, Bool.and_true, decide_eq_true_eq,
      List.mem_cons, List.not_mem_nil, or_false, true_or, or_true, and_true, true_and]
    all_goals solve
      | assumption
      | rfl
      | $solveMore:tactic
      | omega
      | (split <;> solve | simp | (simp only [imp_false] at *; omega))))

macro "verify_strict_reads " "[" defs:ident,* "]" : tactic =>
  `(tactic| verify_strict_reads_using [$[$defs:ident],*] with fail)

end Hence.DSL.Fixed
