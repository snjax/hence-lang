import FormalEVM.IR.Auto.InferReads

/-! Consecutive slots for a flat Nat record. Unsupported fields are rejected
instead of silently disappearing from the deployment and history statements. -/
namespace FormalEVM.IR.Auto.Batch
open Lean Meta Elab

elab "flat_slots " σ:ident : term => do
  let type ← Term.elabType σ
  let some name := type.constName? | throwError "expected a flat record type"
  let env ← getEnv
  unless isStructure env name do throwError "expected a structure"
  withLocalDeclD `state type fun s => do
    let mut slots := #[]
    for field in getStructureFields env name do
      let some proj := getProjFnForField? env name field | throwError "missing projection {field}"
      let value ← mkAppM proj #[s]
      unless ← isDefEq (← inferType value) (mkConst ``Nat) do
        throwError "expected Nat storage at {field}"
      slots := slots.push value
    mkLambdaFVars #[s] (← mkListLit (mkConst ``Nat) slots.toList)

/-- Omitted event catalogues are empty. Eventful replay then rejects
    any reachable LOG without a matching declaration. -/
elab "declared_events " ns:ident : term => do
  let name := ns.getId ++ `events
  if (← getEnv).contains name then
    return mkConst name
  mkListLit (mkConst ``DSL.Fixed.Event) []

/-- Reduce just the named predicate, without executing any user tactic.
An omitted condition is True. An ill-typed declaration is an error. -/
elab "declared_invariant " ns:ident : term => do
  let name := ns.getId ++ `invariant
  match (← getEnv).find? name with
  | none => return mkLambda `s .default (mkConst (ns.getId ++ `State)) (mkConst ``True)
  | some (.defnInfo info) =>
    unless info.levelParams.isEmpty do throwError "expected a monomorphic invariant"
    return info.value
  | some _ => throwError "expected an invariant definition"

end FormalEVM.IR.Auto.Batch
