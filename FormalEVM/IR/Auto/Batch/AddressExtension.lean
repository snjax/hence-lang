import FormalEVM.IR.Auto.Batch.AddressLayout

/-! Layout-preserving migrations for a scalar prefix followed by one
Nat[address] field. Inserting a scalar would move every address slot. -/
namespace FormalEVM.IR.Auto.Batch
open Lean Meta Elab

private def addressColumns (type : Expr) : MetaM (Array (Name × Name)) := do
  let some name := type.constName? | throwError "expected a record type"
  let env ← getEnv
  unless isStructure env name do throwError "expected a structure"
  let fields := getStructureFields env name
  if fields.isEmpty then throwError "missing final Nat[address] field"
  let nat := mkConst ``Nat
  let book ← mkArrow nat nat
  withLocalDeclD `state type fun s => do
    let mut columns := #[]
    for field in fields, i in [:fields.size] do
      let some proj := getProjFnForField? env name field | throwError "missing projection {field}"
      let ty ← inferType (← mkAppM proj #[s])
      if i + 1 == fields.size then
        unless ← isDefEq ty book do throwError "expected final Nat[address] storage at {field}"
      else
        unless ← isDefEq ty nat do throwError "expected Nat storage before the address book at {field}"
      columns := columns.push (field, proj)
    return columns

elab "address_names " σ:ident : term => do
  let fields ← addressColumns (← Term.elabType σ)
  mkListLit (mkConst ``String) (fields.toList.map fun f => mkStrLit f.1.toString)

/-- Each column's position fixes its type in both records. Pass the function
itself to the new constructor, without enumerating keys or using defaults. -/
private def copyAddressRecord (a : Term) (σ : Ident) : Term.TermElabM Expr := do
  let s ← Term.elabTerm a none
  let src ← addressColumns (← instantiateMVars (← inferType s))
  let type ← Term.elabType σ
  let dst ← addressColumns type
  unless src.size == dst.size do
    throwErrorAt σ "the address book must retain the same scalar prefix length"
  let mut args := #[]
  for (field, proj) in src, (target, _) in dst, i in [:src.size] do
    unless field == target do
      throwErrorAt σ "slot {i} must retain field {field}, found {target}"
    args := args.push (← mkAppM proj #[s])
  let ctor := getStructureCtor (← getEnv) type.constName!
  return mkAppN (mkConst ctor.name type.constLevels!) args

elab "extend_address_record " a:term:max &" to " σ:ident : term => copyAddressRecord a σ
elab "project_address_record " a:term:max &" to " σ:ident : term => copyAddressRecord a σ

end FormalEVM.IR.Auto.Batch
