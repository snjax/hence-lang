import Hence.DSL.Fixed.Preservation
import Hence.DSL.Fixed.Normalize
import Hence.DSL.Checked

/-! Success-only dataflow for Fixed APIs. A bound can be used after a bind
only when every returning path of the producer establishes it. Unused producers
can be skipped, with their output left universally quantified. -/
namespace Hence.DSL.Fixed
variable {α β σ : Type} {Q : α → Prop} {P : β → Prop}

def Optional (P : α → Prop) (v : Option α) := ∀ x, v = some x → P x

theorem Optional.chain {v : Option α} {k : α → Option β}
    (head : Optional Q v) (tail : ∀ x, Q x → Optional P (k x)) :
    Optional P (v >>= k) := by
  cases v with
  | none => intro _ h; contradiction
  | some x => exact tail x (head x rfl)

theorem Optional.bind {v : Option α} {k : α → Option β}
    (tail : ∀ x, Optional P (k x)) : Optional P (v >>= k) := by
  cases v with
  | none => intro _ h; contradiction
  | some x => exact tail x

theorem Optional.ret {x : α} (h : Q x) : Optional Q (pure x) :=
  fun _ eq => Option.some.inj eq ▸ h

theorem Optional.branch {c : Prop} [Decidable c] {yes no : Option α}
    (a : c → Optional Q yes) (b : ¬ c → Optional Q no) :
    Optional Q (if c then yes else no) := by
  split
  · exact a ‹_›
  · exact b ‹_›

theorem Optional.dependentBranch {c : Prop} [Decidable c] {yes : c → Option α}
    {no : ¬c → Option α} (a : ∀ h, Optional Q (yes h)) (b : ∀ h, Optional Q (no h)) :
    Optional Q (dite c yes no) := by
  split
  · exact a ‹_›
  · exact b ‹_›

theorem Flow.All.lift {v : Option α} (ok : Optional Q v) : Flow.All Q (liftM v) := by
  cases v with
  | none => trivial
  | some x => exact ok x rfl

theorem Flow.All.chain {m : Flow α} {k : α → Flow β}
    (head : Flow.All Q m) (tail : ∀ x, Q x → Flow.All P (k x)) :
    Flow.All P (m >>= k) := by
  induction m with
  | done x => exact tail x head
  | call _ _ ih => exact fun r => ih r (head r)
  | _ => trivial

/-- Keep the individual producer rules available through a nested bind.
    Only reassociate when no summary for the entire producer matched. -/
theorem Flow.All.reassociate {m : Flow α} {f : α → Flow β} {k : β → Flow σ} {R : σ → Prop}
    (h : Flow.All R (m >>= fun x => f x >>= k)) : Flow.All R ((m >>= f) >>= k) :=
  (congrArg (Flow.All R) (Normalize.bindAssoc m f k)).mpr h

theorem Flow.All.resume {x : α} {k : α → Flow β} (h : Flow.All P (k x)) :
    Flow.All P (pure x >>= k) := h

theorem Flow.All.pair {m : Flow (α × β)} {P : σ → Prop} {k : α × β → Flow σ}
    (tail : ∀ x y, Flow.All P (k (x,y))) : Flow.All P (m >>= k) :=
  .bind fun ⟨x,y⟩ => tail x y

def InWord (n : Nat) := n < 2^256

/-- Opt-in dataflow for relational invariants. A successful subtraction
supplies its own underflow check even when no word bound on x was assumed. -/
theorem Optional.exactSub {x y} :
    Optional (fun z => z = x - y ∧ y ≤ x) (Checked.sub x y) := by
  unfold Checked.sub
  split
  · apply Optional.ret
    exact ⟨rfl, by assumption⟩
  · intro _ h; contradiction

theorem Optional.exactAdd {x y} :
    Optional (fun z => z = x + y ∧ InWord z) (Checked.add x y) := by
  unfold Checked.add
  split
  · apply Optional.ret
    exact ⟨rfl, by assumption⟩
  · intro _ h; contradiction

theorem Optional.add {x y} : Optional InWord (Checked.add x y) := by
  unfold Checked.add
  split
  · exact Optional.ret ‹_›
  · intro _ h; contradiction

theorem Optional.mul {x y} : Optional InWord (Checked.mul x y) := by
  unfold Checked.mul
  split
  · exact Optional.ret ‹_›
  · intro _ h; contradiction

theorem Optional.sub {x y} (bound : InWord x) : Optional InWord (Checked.sub x y) := by
  unfold Checked.sub
  split
  · exact Optional.ret (Nat.lt_of_le_of_lt (Nat.sub_le x y) bound)
  · intro _ h; contradiction

theorem Optional.div {x y} (bound : InWord x) : Optional InWord (Checked.div x y) := by
  unfold Checked.div
  split
  · intro _ h; contradiction
  · exact Optional.ret (Nat.lt_of_le_of_lt (Nat.div_le_self x y) bound)

def Context.Canonical (c : Context) := c.sender < 2^160 ∧ c.self < 2^160 ∧ InWord c.time

def Maintains (P : σ → Prop) (d : Endpoint σ) : Prop :=
  ∀ s c xs, P s → c.Canonical → Flow.All (fun r => P r.state) (d.admit s c xs)

def Stable (P : σ → Prop) (ds : List (Endpoint σ)) : Prop :=
  ∀ d ∈ ds, Maintains P d

section
variable {R : σ → Prop}
theorem Maintains.query {name : String} {ts : List Field} {out : Atom}
    {f : σ → Context → Args ts (Flow Nat)} : Maintains R (query name ts out f) :=
  fun s c xs init _ => Preserves.query s c xs init

theorem Maintains.action {name : String} {ts : List Field}
    {f : σ → Context → Args ts (Flow (Result σ))}
    (safe : ∀ s c, R s → c.Canonical → Inputs (Flow.All (fun r => R r.state)) ts (f s c)) :
    Maintains R (action name ts f) := by
  intro s c xs init env
  unfold Endpoint.admit
  split
  next valid => exact (safe s c init env).applied valid
  · trivial

theorem Maintains.ackAction {name : String} {ts : List Field}
    {f : σ → Context → Args ts (Flow (Result σ))}
    (safe : ∀ s c, R s → c.Canonical → Inputs (Flow.All (fun r => R r.state)) ts (f s c)) :
    Maintains R (ackAction name ts f) := by
  intro s c xs init env
  unfold Endpoint.admit
  split
  next valid => exact Flow.All.acknowledge <| (safe s c init env).applied valid
  · trivial

theorem Stable.nil : Stable R [] := by simp [Stable]
theorem Stable.cons {d : Endpoint σ} {ds} (hd : Maintains R d) (tl : Stable R ds) :
    Stable R (d :: ds) := by
  intro e h
  rcases List.mem_cons.mp h with eq|mem
  · exact eq.symm ▸ hd
  · exact tl e mem
end

/-- An extension lemma has conclusion Optional Q m or Flow.All Q m. It
may have premises marked with ?_ in the rule list. The tactic generates
those proof obligations in the scope *before* the bound variable. -/
macro "value_rule " "[" tests:term,* "]" : tactic => do
  let mut tac ← `(tactic| fail "no bound producer")
  for rule in tests.getElems.reverse do
    tac ← `(tactic| first
      | (with_reducible refine Flow.All.chain (Flow.All.lift $rule) ?_ <;> try intro x hx)
      | (with_reducible refine Flow.All.chain $rule ?_ <;> try intro x hx)
      | (with_reducible refine Optional.chain $rule ?_ <;> try intro x hx)
      | (with_reducible refine $rule)
      | ($tac:tactic))
  return tac

macro "derive_with " "[" rules:term,* "]" : tactic =>
  `(tactic| (
    repeat' first
      | (with_reducible intro)
      | (with_reducible refine Flow.All.required ?_; intro)
      | (with_reducible refine Flow.All.insisted ?_; intro)
      | (with_reducible refine Flow.All.requireOrBind ?_; intro)
      | (with_reducible refine Flow.All.ret ?_)
      | (with_reducible refine Flow.All.lift ?_)
      | (with_reducible exact Flow.All.fail)
      | (with_reducible exact Flow.All.reason)
      | (with_reducible refine Flow.All.branch ?_ ?_ <;> intro)
      | (with_reducible refine Optional.ret ?_)
      | (with_reducible refine Optional.branch ?_ ?_ <;> intro)
      | (with_reducible refine Optional.dependentBranch ?_ ?_ <;> intro)
      | (value_rule [$[$rules],*])
      | (with_reducible refine Flow.All.reassociate ?_)
      | (with_reducible refine Flow.All.resume ?_)
      | (with_reducible refine Flow.All.pair ?_; intro x y)
      | (with_reducible refine Flow.All.bind ?_; intro)
      | (with_reducible refine Optional.bind ?_; intro)))


macro "derive_bounds " "[" rules:term,* "]" : tactic =>
  `(tactic| derive_with [Optional.add, Optional.mul, Optional.sub ?_, Optional.div ?_, $[$rules],*])

/-- Verify the entire API with one set of primitive producer rules. The
tactic following 'finish' solves the remaining scalar and projection goals
from the context and the initial predicate. -/
macro "verify_bounds_by " table:ident " with " "[" defs:ident,* "]"
    " using " derive:tactic " finish " close:tacticSeq : tactic =>
  `(tactic| (
    unfold $table:ident
    repeat' with_reducible apply Stable.cons
    all_goals first
      | exact Stable.nil
      | exact Maintains.query
      | ((first | apply Maintains.action | apply Maintains.ackAction)
         intro s c before context
         simp only [Context.Canonical,InWord] at context
         simp only [$[$defs:ident],*] at before
         simp only [Inputs, Field.Legal, Atom.Legal, $[$defs:ident],*]
         intros
         $derive:tactic
         all_goals try dsimp only
         all_goals try simp only [InWord, $[$defs:ident],*, forall_const, and_true, true_and] at *
         all_goals try simp only [before, context, *, and_true, true_and, and_self]
         all_goals ($close:tacticSeq))))

macro "verify_bounds " table:ident " with " "[" defs:ident,* "]"
    " using " "[" rules:term,* "]" " finish " close:tacticSeq : tactic =>
  `(tactic| verify_bounds_by $table:ident with [$[$defs:ident],*]
      using derive_bounds [$[$rules],*] finish $close:tacticSeq)

end Hence.DSL.Fixed
