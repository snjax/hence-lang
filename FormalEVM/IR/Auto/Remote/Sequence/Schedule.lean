import FormalEVM.IR.Auto.Remote.Linear
import Lean.Meta.AppBuilder

namespace FormalEVM.IR.Auto.FrameProof.Remote.Sequence
open DSL.Fixed

/-- Checked arithmetic may be reordered only when both failures are the
same unobservable failure and the selected operation is independent of
the earlier result. Calls, named errors and any other effects are barriers. -/
theorem pullOption {α : Type} (x : Option Nat) (p : Nat → DSL.Fixed.Flow α)
    (y : Option Nat) (k : Nat → Nat → DSL.Fixed.Flow α)
    (h : ∀ a, p a = DSL.Fixed.Flow.bind (liftM y) (k a)) :
    DSL.Fixed.Flow.bind (liftM x) p =
    DSL.Fixed.Flow.bind (liftM y) (fun b => DSL.Fixed.Flow.bind (liftM x) fun a => k a b) := by
  cases x with
  | none => cases y <;> rfl
  | some a => exact (h a).trans (by cases y <;> rfl)

open Lean Meta Elab Tactic

private def checkedOp (e : Expr) : Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``DSL.Checked.Bin.eval 3 then
    let b := e.appFn!.appFn!.appArg!
    let op := if b.isConstOf ``DSL.Checked.Bin.add then ``DSL.Checked.add
      else if b.isConstOf ``DSL.Checked.Bin.sub then ``DSL.Checked.sub
      else if b.isConstOf ``DSL.Checked.Bin.mul then ``DSL.Checked.mul
      else if b.isConstOf ``DSL.Checked.Bin.div then ``DSL.Checked.div
      else Name.anonymous
    if op == Name.anonymous then e else mkApp2 (mkConst op) e.appFn!.appArg! e.appArg!
  else e

private def sameOp (x y : Expr) : Bool :=
  x == y || ((x.isAppOfArity ``DSL.Checked.mul 2 || x.isAppOfArity ``DSL.Checked.add 2) &&
    mkApp2 x.getAppFn x.appArg! x.appFn!.appArg! == y)

private def pullAt (want : Expr) : Expr → Nat → MetaM (Expr × Expr × Expr)
  | _, 0 => failure
  | term, n+1 => do
    let term := term.consumeMData
    unless term.isAppOfArity ``DSL.Fixed.Flow.bind 4 do failure
    let lift := term.appFn!.appArg!.consumeMData
    unless lift.isAppOfArity ``liftM 5 && lift.appFn!.appArg!.isConstOf ``Nat &&
      lift.getAppArgs[0]!.isConstOf ``Option do failure
    let op := lift.appArg!
    let k := term.appArg!
    if sameOp want op then return (op,k,← mkEqRefl term)
    withLocalDeclD `v (mkConst ``Nat) fun a => do
      let (selected,rest,h) ← pullAt want (mkApp k a).headBeta n
      if selected.containsFVar a.fvarId! then failure
      let f ← mkLambdaFVars #[a] rest
      let h ← mkLambdaFVars #[a] h
      let pf ← mkAppM ``pullOption #[op,k,selected,f,h]
      let some (_,_,rhs) := (← inferType pf).eq? | failure
      return (selected,rhs.appArg!,pf)

/-- Select the first matching independent checked computation in a pure
prefix. Only the kernel-checked equality transports the replay goal. -/
elab "schedule_edge" : tactic => withMainContext do
  let goal ← getMainGoal
  let g ← instantiateMVars (← goal.getType)
  unless g.isAppOfArity ``edge 5 do failure
  let want := checkedOp g.getAppArgs[2]!
  unless want.isAppOf ``DSL.Checked.mul || want.isAppOf ``DSL.Checked.sub ||
    want.isAppOf ``DSL.Checked.add || want.isAppOf ``DSL.Checked.div do failure
  let (_,_,pf) ← pullAt want g.appArg! 128
  let some (_,lhs,rhs) := (← inferType pf).eq? | failure
  if lhs == rhs then failure
  let next ← mkFreshExprMVar (mkApp g.appFn! rhs) .syntheticOpaque
  goal.assign (← mkEqMPR (← mkCongrArg g.appFn! pf) next)
  replaceMainGoal [next.mvarId!]

end FormalEVM.IR.Auto.FrameProof.Remote.Sequence
