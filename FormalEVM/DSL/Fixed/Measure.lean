import FormalEVM.DSL.Fixed.Declarations
import FormalEVM.DSL.Source.Expressions

/-! Parse the requested observable inside Lean. A query is data. It cannot
    introduce a free Lean constant, local definition or tactic. -/
namespace FormalEVM.DSL.Fixed.Measure
open Lean Meta Elab

private def compile (fields : List (String × Name)) (s : Lean.Expr) :
    DSL.Expr → MetaM Lean.Expr
  | .scalar n => do
    let some proj := fields.lookup n | throwError "unknown field {n}"
    let value ← mkAppM proj #[s]
    unless ← isDefEq (← inferType value) (mkConst ``Nat) do
      throwError "expected Nat at {n}"
    return value
  | .lit n => return mkRawNatLit n
  | .add a b => do return mkNatAdd (← compile fields s a) (← compile fields s b)
  | .mul a b => do return mkNatMul (← compile fields s a) (← compile fields s b)
  | _ => throwError "expected a total expression using Nat fields, literals, + and *"

elab "fixed_measure " σ:ident " from " q:str : term => do
  let type ← Term.elabType σ
  let some name := type.constName? | throwError "expected State"
  let env ← getEnv
  unless isStructure env name do throwError "expected a record"
  let fields ← (getStructureFields env name).toList.mapM fun f => do
    let some proj := getProjFnForField? env name f | throwError "no projection for {f}"
    return (f.toString, proj)
  let vars : Source.Bindings := fields.map fun (n,_) => (n, ⟨.nat,.scalar n,false⟩)
  let parsed := do
    let (v, []) ← Source.value {} vars (← Source.tokenize (q.getString.toUTF8.data.toList.map UInt8.toNat))
      | throw "trailing input in observable"
    v.nat
  let .ok expr := parsed | throwErrorAt q "invalid observable {repr parsed}"
  withLocalDeclD `s type fun s => do
    mkLambdaFVars #[s] (← compile fields s expr)

end FormalEVM.DSL.Fixed.Measure
