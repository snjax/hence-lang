import FormalEVM.IR.Auto.Batch.Layout

/-! Proposal layout for a Fixed state with one address-indexed field.
The scalar prefix keeps declaration order even when the book occurs in
the middle. No size or storage representation is assumed for the book. -/
namespace FormalEVM.IR.Auto.Batch
open Lean Meta Elab

private def addressLayout (σ : Ident) (pairs := false) :
    Term.TermElabM (Expr × Expr × Option Expr) := do
  let type ← Term.elabType σ
  let some name := type.constName? | throwError "expected a record type"
  let env ← getEnv
  unless isStructure env name do throwError "expected a structure"
  let nat := mkConst ``Nat
  let table ← mkArrow nat nat
  let relation ← mkArrow nat table
  withLocalDeclD `state type fun s => do
    let mut slots := #[]
    let mut book := none
    let mut limits := none
    for field in getStructureFields env name do
      let some proj := getProjFnForField? env name field | throwError "missing projection {field}"
      let value ← mkAppM proj #[s]
      let ty ← inferType value
      if ← isDefEq ty nat then
        slots := slots.push value
      else if ← isDefEq ty table then
        if book.isSome then throwError "expected only one Nat[address] field, found another at {field}"
        book := some (mkConst proj)
      else if pairs && (← isDefEq ty relation) then
        if limits.isSome then throwError "duplicate Nat[address, address] field at {field}"
        limits := some (mkConst proj)
      else
        throwError "expected Nat or Nat[address] storage at {field}"
    let some projection := book | throwError "missing Nat[address] field"
    if pairs && limits.isNone then throwError "missing Nat[address, address] field"
    return (← mkLambdaFVars #[s] (← mkListLit nat slots.toList), projection, limits)

elab "address_prefix " σ:ident : term => return (← addressLayout σ).1
elab "address_field " σ:ident : term => return (← addressLayout σ).2.1

-- Keep the ordinary layout strict. Only the pair-aware profile can select
-- a scalar prefix without also rejecting a second, binary table.
elab "pair_prefix " σ:ident : term => return (← addressLayout σ true).1
elab "pair_book " σ:ident : term => return (← addressLayout σ true).2.1
elab "pair_field " σ:ident : term => do
  let some proj := (← addressLayout σ true).2.2 | throwError "missing pair table"
  return proj

end FormalEVM.IR.Auto.Batch
