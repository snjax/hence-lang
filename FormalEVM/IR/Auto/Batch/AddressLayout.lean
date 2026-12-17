import FormalEVM.IR.Auto.Batch.Layout

/-! Proposal layout for a Fixed state with one address-indexed field.
The scalar prefix keeps declaration order even when the book occurs in
the middle. No size or storage representation is assumed for the book. -/
namespace FormalEVM.IR.Auto.Batch
open Lean Meta Elab

/-- Keep declaration order as well as the physical layout. Migrations
compare the former and use the same field classification as deployment. -/
structure AddressLayout where
  scalars : Expr
  book : Expr
  limits : Option Expr
  columns : Array (Name × Name × Expr) -- field, projection, canonical type
  fields : Expr -- scalar projections, before reserved storage
  reserved : Nat
  addressMask : Nat -- declaration indices, including the two indexed fields

private def layoutNumber (name : Name) : MetaM Nat := do
  let some (.defnInfo info) := (← getEnv).find? name | return 0
  let some n ← getNatValue? (← whnf info.value) | throwError "expected a numeral for {name}"
  return n

def inspectAddressLayout (type : Expr) (pairs : Bool) : MetaM AddressLayout := do
  let some name := type.constName? | throwError "expected a record type"
  let env ← getEnv
  unless isStructure env name do throwError "expected a structure"
  let reserved ← layoutNumber (name ++ `__fixedReserved)
  if reserved > (← MonadRecDepth.getMaxRecDepth) then
    throwError "storage reservation exceeds maxRecDepth"
  let addressMask ← layoutNumber (name ++ `__fixedAddressMask)
  let nat := mkConst ``Nat
  let table ← mkArrow nat nat
  let relation ← mkArrow nat table
  withLocalDeclD `state type fun s => do
    let mut slots := #[]
    let mut columns := #[]
    let mut book := none
    let mut limits := none
    for field in getStructureFields env name do
      let some proj := getProjFnForField? env name field | throwError "missing projection {field}"
      let value ← mkAppM proj #[s]
      let ty ← inferType value
      if ← isDefEq ty nat then
        slots := slots.push value
        columns := columns.push (field, proj, nat)
      else if ← isDefEq ty table then
        if book.isSome then throwError "expected only one Nat[address] field, found another at {field}"
        book := some (mkConst proj)
        columns := columns.push (field, proj, table)
      else if pairs && (← isDefEq ty relation) then
        if limits.isSome then throwError "duplicate Nat[address, address] field at {field}"
        limits := some (mkConst proj)
        columns := columns.push (field, proj, relation)
      else if pairs then
        throwError "expected Nat, Nat[address] or Nat[address, address] storage at {field}"
      else
        throwError "expected Nat or Nat[address] storage at {field}"
    let some projection := book | throwError "missing Nat[address] field"
    if pairs && limits.isNone then throwError "missing Nat[address, address] field"
    let fields ← mkLambdaFVars #[s] (← mkListLit nat slots.toList)
    let scalars ← if reserved == 0 then pure fields else
      mkLambdaFVars #[s] (← mkListLit nat (slots.toList ++ List.replicate reserved (mkNatLit 0)))
    return ⟨scalars, projection, limits, columns, fields, reserved, addressMask⟩

private def addressLayout (σ : Ident) (pairs := false) : Term.TermElabM AddressLayout := do
  inspectAddressLayout (← Term.elabType σ) pairs

elab "address_prefix " σ:ident : term => return (← addressLayout σ).scalars
elab "address_field " σ:ident : term => return (← addressLayout σ).book

-- Keep the ordinary layout strict. Only the pair-aware profile can select
-- a scalar prefix without also rejecting a second, binary table.
elab "pair_prefix " σ:ident : term => return (← addressLayout σ true).scalars
elab "pair_book " σ:ident : term => return (← addressLayout σ true).book
elab "pair_field " σ:ident : term => do
  let some proj := (← addressLayout σ true).limits | throwError "missing pair table"
  return proj

end FormalEVM.IR.Auto.Batch
