import Hence.ThreePool.Words

/-! Derive a word bound from a successful Option result. Keep a conditional
summary at each bind and follow only the producers needed by the selected
projection. A discarded computation need not satisfy any width obligation. -/
namespace Hence.ThreePool.ResultBounds
open DSL.Fixed DSL.ThreePool DSL.ThreePool.Math

theorem source {α β : Type} (Q : α → Prop) {P : β → Prop} {v : Option α} {k : α → Option β}
    (tail : ∀ x, (Optional Q v → Q x) → Optional P (k x)) : Optional P (v >>= k) := by
  cases v with
  | none => intro _ h; contradiction
  | some x => exact tail x (fun bound => bound x rfl)

theorem fromSuccess {α : Type} {v : Option α} {x : α} (h : v = some x) (P : α → Prop)
    (safe : Optional P v) : P x := safe x h

/-- Only the zero-step case returns the seed without passing it through an update. -/
theorem iteration {step : Nat → Option Nat} {n v : Nat}
    (seed : n = 0 → InWord v) (ok : ∀ i, Optional InWord (step i)) :
    Optional InWord (iterate step n v) := by
  induction n generalizing v with
  | zero => rw [iterate]; exact Optional.ret (seed rfl)
  | succ n ih =>
    rw [iterate]
    exact Optional.chain (ok v) fun _ bound =>
      Optional.branch (fun _ => Optional.ret bound) (fun _ => ih (fun _ => bound))

theorem packed {x y z} (a : InWord x) (b : InWord y) (c : InWord z) :
    Triple.Fits ⟨x,y,z⟩ := ⟨a,b,c⟩

open Lean Meta Elab Tactic in
/-- Use just the matching bind hypothesis. Unfold one nonrecursive producer
when a summary is unavailable, without reducing its arguments or its callers. -/
elab "follow_option_source" : tactic => liftMetaTactic fun g => do
  let t ← instantiateMVars (← g.getType)
  if t.isAppOf ``Optional then
    let e := t.appArg!.headBeta
    let some name := e.getAppFn.constName? | failure
    if ← isRecursiveDefinition name then failure
    let some next ← unfoldDefinition? e | failure
    return [← g.change (mkApp t.appFn! next)]
  unless t.isAppOf ``InWord || t.isAppOf ``Triple.Fits do failure
  let some h := (← getLCtx).findDeclRev? fun d => do
    guard (d.type.isForall && d.type.bindingDomain!.isAppOf ``Optional && d.type.bindingBody! == t)
    return d.toExpr
    | failure
  g.apply h

macro "derive_option_word" : tactic => `(tactic| (
  repeat' first
    | with_reducible assumption
    | with_reducible exact Words.divide
    | with_reducible exact Optional.add
    | with_reducible exact Optional.mul
    | with_reducible refine Optional.sub ?_
    | with_reducible refine Optional.div ?_
    | ((with_reducible refine iteration ?_ ?_) <;> first
       | with_reducible assumption
       | (intro arg
          first
            | contradiction
            | exact False.elim (Nat.succ_ne_zero _ arg)
            | exact False.elim (Nat.add_one_ne_zero _ arg)
            | exact False.elim (Nat.ne_of_gt (by assumption) arg)
            | skip))
    | (with_reducible refine source InWord ?_; intro x hx)
    | (with_reducible refine source Triple.Fits ?_; intro x hx)
    | (with_reducible refine Optional.bind ?_; intro)
    | (with_reducible refine Optional.branch ?_ ?_ <;> intro)
    | (with_reducible refine Optional.dependentBranch ?_ ?_ <;> intro)
    | (with_reducible refine Optional.ret ?_; try dsimp only)
    | with_reducible refine Words.indexed ?_
    | follow_option_source
    | with_reducible refine packed ?_ ?_ ?_
    | (unfold InWord; first | assumption | decide)
  done))

/-- For a custom result type, pass the projection predicate after `using`. -/
macro "option_word " h:term " using " p:term : tactic =>
  `(tactic| (refine fromSuccess $h $p ?_; derive_option_word))

macro "option_word " h:term : tactic => `(tactic| (
  first
    | refine fromSuccess $h InWord ?_
    | refine fromSuccess $h (fun n : Change => InWord n.shares) ?_
    | refine fromSuccess $h (fun n : Nat × Nat => InWord n.1) ?_
  derive_option_word))

theorem mulDiv {x y d r} (h : Math.mulDiv x y d = some r) : r < 2^256 := by option_word h

theorem sub {x y r} (h : DSL.Checked.sub x y = some r) (hx : x < 2^256) : r < 2^256 := by
  option_word h

theorem mint {b u amp rate admin supply d0 net}
    (h : Math.mint b u amp rate admin supply d0 = some net) : net.shares < 2^256 := by option_word h

theorem burn {b a amp fee admin supply net}
    (h : Math.burn b a amp fee admin supply = some net) : net.shares < 2^256 := by option_word h

theorem single {b amp rate supply shares i r}
    (h : Math.single b amp rate supply shares i = some r) : r.1 < 2^256 := by option_word h

theorem exchange {b amp fee admin i j dx r}
    (h : Math.exchange b amp fee admin i j dx = some r) : r.1 < 2^256 := by option_word h

end Hence.ThreePool.ResultBounds
