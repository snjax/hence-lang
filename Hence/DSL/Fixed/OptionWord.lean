import Lean.Elab.Tactic.Basic
import Lean.Meta.Tactic.Apply
import Lean.Meta.Tactic.Replace
import Hence.DSL.Fixed.Bounds

/-! Derive a word bound from a successful Option result. Keep a conditional
summary at each bind and follow only the producers needed by the selected
projection. A discarded computation need not satisfy any width obligation. -/
namespace Hence.DSL.Fixed.OptionWord

theorem source {α β : Type} (Q : α → Prop) {P : β → Prop} {v : Option α} {k : α → Option β}
    (tail : ∀ x, (Optional Q v → Q x) → Optional P (k x)) : Optional P (v >>= k) := by
  cases v with
  | none => intro _ h; contradiction
  | some x => exact tail x (fun bound => bound x rfl)

theorem fromSuccess {α : Type} {v : Option α} {x : α} (h : v = some x) (P : α → Prop)
    (safe : Optional P v) : P x := safe x h

theorem rejected {α : Type} {P : α → Prop} : Optional P none := by
  intro _ h
  contradiction

theorem accepted {α : Type} {P : α → Prop} {x} (h : P x) : Optional P (some x) :=
  Optional.ret h

open Lean Meta Elab Tactic in
/-- Find the successful producer of the value used by the projection.
An equality returning a constructor such as `some (a,b)` uses a separate rule. -/
elab "project_option_result" h:(ppSpace term)? : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let proof ← match h with
    | some h => Term.elabTerm h none
    | none => do
      let some proof := (← getLCtx).findDeclRev? fun d => do
        let_expr Eq _ _ rhs := d.type | none
        let_expr Option.some _ x := rhs | none
        guard (x.isFVar && target.containsFVar x.fvarId!)
        return d.toExpr
        | failure
      pure proof
  let_expr Eq _ _ rhs := (← inferType proof) | failure
  let_expr Option.some _ x := rhs | failure
  unless x.isFVar do failure
  let pred ← mkLambdaFVars #[x] target
  let rule ← mkAppM ``fromSuccess #[proof,pred]
  liftMetaTactic (·.apply rule)

open Lean Meta Elab Tactic in
elab "follow_option_source" : tactic => liftMetaTactic fun g => do
  let t ← instantiateMVars (← g.getType)
  if t.isAppOf ``Optional then failure
  let some h := (← getLCtx).findDeclRev? fun d => do
    guard (d.type.isForall && d.type.bindingDomain!.isAppOf ``Optional && d.type.bindingBody! == t)
    return d.toExpr
    | failure
  g.apply h

open Lean Meta Elab Tactic in
/-- Open one nonrecursive producer without reducing its arguments. -/
elab "open_option_producer" : tactic => liftMetaTactic1 fun g => do
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOf ``Optional do failure
  let e := t.appArg!.headBeta
  let some name := e.getAppFn.constName? | failure
  if ← isRecursiveDefinition name then failure
  let some next ← unfoldDefinition? e | failure
  g.change (mkApp t.appFn! next)

/-- An extension may add producer summaries, extra bind predicates and
projection rules with `macro_rules`. Each rule must fail on unrelated goals. -/
macro "option_word_rule" : tactic => `(tactic| first
  | with_reducible exact Optional.add
  | with_reducible exact Optional.mul
  | with_reducible refine Optional.sub ?_
  | with_reducible refine Optional.div ?_
  | (with_reducible refine source InWord ?_; intro x hx))

macro "derive_option_word" : tactic => `(tactic| (
  repeat' first
    | with_reducible assumption
    | follow_option_source
    | option_word_rule
    | (with_reducible refine Optional.bind ?_; intro)
    | (with_reducible refine Optional.branch ?_ ?_ <;> intro)
    | (with_reducible refine Optional.dependentBranch ?_ ?_ <;> intro)
    | with_reducible exact rejected
    | (with_reducible refine accepted ?_; try dsimp only)
    | (with_reducible refine Optional.ret ?_; try dsimp only)
    | open_option_producer
    | (unfold InWord; first | assumption | decide)
  done))

macro "option_word_constructor " h:term : tactic => `(tactic| first
  | refine fromSuccess $h InWord ?_
  | refine fromSuccess $h (fun n : Nat × Nat => InWord n.1) ?_)

/-- Infer the successful call and projection from the result being bounded. -/
macro "option_word" : tactic => `(tactic| (
  change InWord _
  project_option_result;
  derive_option_word))

/-- Pass a predicate explicitly for a destructured result or a custom projection. -/
macro "option_word " h:term " using " p:term : tactic =>
  `(tactic| (refine fromSuccess $h $p ?_; derive_option_word))

macro "option_word " h:term : tactic => `(tactic| (
  change InWord _
  first
    | project_option_result $h
    | option_word_constructor $h
  derive_option_word))

end Hence.DSL.Fixed.OptionWord
