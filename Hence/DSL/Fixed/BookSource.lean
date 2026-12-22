import Hence.DSL.Fixed.Source
import Hence.DSL.Service.Stages
import Lean.Elab.Deriving.ToExpr
import Lean.Meta.Reduce
import Lean.Meta.Transform

/- Specialize the closed denotation for Fixed inference. Delivery checks
definitional equality against Row.endpoint, independently of this code. -/
open Hence DSL.Fixed

namespace HenceSourceBook
open Lean Meta

deriving instance Lean.ToExpr for DSL.Source.Program
deriving instance Lean.ToExpr for DSL.Source.Factory
deriving instance Lean.ToExpr for Atom
deriving instance Lean.ToExpr for Field
deriving instance Lean.ToExpr for Event
deriving instance Lean.ToExpr for Operand
deriving instance Lean.ToExpr for Emission
deriving instance Lean.ToExpr for Operation
deriving instance Lean.ToExpr for ErrorDecl
deriving instance Lean.ToExpr for Guard
deriving instance Lean.ToExpr for Row
deriving instance Lean.ToExpr for Model

private def specialize (r : Row) : MetaM Expr := do
  let kept := [``LE.le, ``requireOr, ``ite, ``query, ``action, ``ackAction, ``Bind.bind, ``Pure.pure, ``liftM,
    ``transferUnits, ``finiteDebit, ``DSL.Checked.sub, ``Context.sender, ``State.supply,
    ``State.balances, ``State.limits]
  withCanUnfoldPred (fun cfg info =>
      if kept.contains info.name then pure false else canUnfoldDefault cfg info) do
    reduce (mkApp (mkConst ``Row.endpoint) (toExpr r))

private def bytes (id : Ident) : Elab.Term.TermElabM (List Nat) := do
  let raw ← Elab.Term.elabTerm id none
  let some nums ← getListLitOf? (← zetaReduce (← whnf raw)) getNatValue? | throwError "expected literal bytes"
  return nums.toList

elab "book_factory% " raw:ident : term => do
  match DSL.Source.Factory.parse (← bytes raw) with
  | .ok f => return toExpr f
  | .error why => throwError "{why}"

def parseLiteral (id : Ident) : Elab.Term.TermElabM Model := do
  match parse (← bytes id) with
  | .error why => throwError "{why}"
  | .ok model => return model

elab "book_model% " raw:ident : term => do
  return toExpr (← parseLiteral raw)

elab "book_methods% " raw:ident : term => do
  let m ← parseLiteral raw
  mkListLit (mkApp (mkConst ``Endpoint) (mkConst ``State)) (← m.rows.mapM (fun r => liftM (specialize r)))

end HenceSourceBook
