import FormalEVM.DSL.Fixed.Declarations
import FormalEVM.IR.Auto.InferReads

/-! Consecutive slots for a flat Nat record. Unsupported fields are rejected
instead of silently disappearing from the deployment and history statements. -/
namespace FormalEVM.IR.Auto.Batch
open Lean Meta Elab

/-- Read layout metadata emitted by the Fixed DSL. Plain Nat records and
records without reservations use the all-zero mask and zero-sized gap. -/
def layoutNumber (name : Name) : MetaM Nat := do
  let some (.defnInfo info) := (← getEnv).find? name | return 0
  let some n ← getNatValue? (← whnf info.value) | throwError "expected a numeral for {name}"
  return n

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

end FormalEVM.IR.Auto.Batch
