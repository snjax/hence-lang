import FormalEVM.IR.Auto.Batch.AddressLayout

/-! A mixed layout can interleave scalars, the address book and the
two-address table. Both versions must agree on every declaration. -/
namespace FormalEVM.IR.Auto.Batch
open Lean Meta Elab

elab "pair_names " σ:ident : term => do
  let layout ← inspectAddressLayout (← Term.elabType σ) true
  mkListLit (mkConst ``String) (layout.columns.toList.map fun f => mkStrLit f.1.toString)

/-- Copy the projections themselves, including both complete functions.
Checking names alone would let the two tables exchange arities. -/
private def copyPairRecord (a : Term) (σ : Ident) : Term.TermElabM Expr := do
  let s ← Term.elabTerm a none
  let src ← inspectAddressLayout (← instantiateMVars (← inferType s)) true
  let type ← Term.elabType σ
  let dst ← inspectAddressLayout type true
  unless src.columns.size == dst.columns.size do
    throwErrorAt σ "the pair layout must retain the same scalar prefix length"
  let mut args := #[]
  for (field, proj, ty) in src.columns, (target, _, other) in dst.columns,
      i in [:src.columns.size] do
    unless field == target do
      throwErrorAt σ "slot {i} must retain field {field}, found {target}"
    unless ← isDefEq ty other do
      throwErrorAt σ "slot {i} must retain the type of field {field}"
    args := args.push (← mkAppM proj #[s])
  let ctor := getStructureCtor (← getEnv) type.constName!
  return mkAppN (mkConst ctor.name type.constLevels!) args

elab "extend_pair_record " a:term:max &" to " σ:ident : term => copyPairRecord a σ
elab "project_pair_record " a:term:max &" to " σ:ident : term => copyPairRecord a σ

end FormalEVM.IR.Auto.Batch
