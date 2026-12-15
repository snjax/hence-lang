import FormalEVM.DSL.Source.Expressions
import Lean

/-! A postcondition is closed data. Only the projections of the chosen
record may occur in the two-state proposition passed to the prover. -/
namespace FormalEVM.DSL.Fixed.PostExpr
open Lean Meta Elab

private structure Scope where
  fields : List (String × Name)
  types : Source.Catalog
  names : Source.Bindings
  input : Lean.Expr
  output : Lean.Expr

private def Scope.project (ctx : Scope) (s : Lean.Expr) (field : String) : MetaM Lean.Expr := do
  let some proj := ctx.fields.lookup field | throwError "unknown field {field}"
  let value ← mkAppM proj #[s]
  unless ← isDefEq (← inferType value) (mkConst ``Nat) do
    throwError "expected Nat at {field}"
  return value

private def Scope.value (ctx : Scope) : DSL.Expr → MetaM Lean.Expr
  | .scalar n => ctx.project ctx.input n
  | .field n (.arg 0) => ctx.project ctx.output n
  | .lit n => return mkRawNatLit n
  | .add a b => do return mkNatAdd (← ctx.value a) (← ctx.value b)
  | .mul a b => do return mkNatMul (← ctx.value a) (← ctx.value b)
  | _ => throwError "expected a Nat field, result.field, decimal literal, + or *"

private def Scope.comparison (ctx : Scope) : DSL.Expr → MetaM Lean.Expr
  | .eq a b => do mkEq (← ctx.value a) (← ctx.value b)
  | .ne a b => do mkAppM ``Ne #[← ctx.value a, ← ctx.value b]
  -- A local typeclass instance must not redefine the order on words.
  | .le a b => do
    return mkApp4 (mkConst ``LE.le [.zero]) (mkConst ``Nat)
      (mkConst ``instLENat) (← ctx.value a) (← ctx.value b)
  | .lt a b => do
    return mkApp4 (mkConst ``LT.lt [.zero]) (mkConst ``Nat)
      (mkConst ``instLTNat) (← ctx.value a) (← ctx.value b)
  | _ => throwError "expected a comparison"

-- Try a comparison first so arithmetic parentheses stay with Source.condition.
-- Only parentheses around propositions and right-associative && are added here.
private def Scope.read (ctx : Scope) : Nat → Source.Tokens → MetaM (Lean.Expr × Source.Tokens)
  | 0, _ => throwError "postcondition exceeds nesting limit"
  | k+1, ts => do
    let (p, rest) ← match Source.condition ctx.types ctx.names ts with
      | .ok (e, rest) => pure (← ctx.comparison e, rest)
      | .error err => do
        let "(" :: inner := ts | throwError "{err}"
        let (p, ")" :: tail) ← ctx.read k inner | throwError "expected )"
        pure (p, tail)
    let "&&" :: more := rest | return (p, rest)
    let (q, tail) ← ctx.read k more
    return (mkAnd p q, tail)

elab "fixed_post " σ:ident " from " q:str : term => withRef q do
  let type ← Term.elabType σ
  let some name := type.constName? | throwErrorAt σ "expected a state record"
  let env ← getEnv
  unless isStructure env name do throwErrorAt σ "expected a state record"
  let fields ← (getStructureFields env name).toList.mapM fun f => do
    let some proj := getProjFnForField? env name f | throwError "no projection for {f}"
    return (f.toString, proj)
  let .ok ts := Source.tokenize (q.getString.toUTF8.data.toList.map UInt8.toNat)
    | throwError "invalid characters in postcondition"
  -- Source folds literal powers before producing an AST.
  if ts.contains "^" then throwError "powers are not supported in postconditions"
  let types : Source.Catalog := {entities := [("result", fields.map Prod.fst)]}
  let names : Source.Bindings := ("result", ⟨.entity "result", .arg 0, false⟩) ::
    fields.map fun (n, _) => (n, ⟨.nat, .scalar n, false⟩)
  withLocalDeclD `s type fun s => withLocalDeclD `t type fun t => do
    let ctx : Scope := ⟨fields, types, names, s, t⟩
    let (p, []) ← ctx.read 64 ts | throwError "trailing input in postcondition"
    mkLambdaFVars #[s, t] p

end FormalEVM.DSL.Fixed.PostExpr
