import FormalEVM.IR.Auto.Batch.Layout
import FormalEVM.IR.Auto.ErrorABI

/-! Append-only migrations for the consecutive Nat slots of `flat_slots`.
Expose field names in the same order used for copying the entry state. -/
namespace FormalEVM.IR.Auto.Batch
open Lean Meta Elab

private def columns (type : Expr) : MetaM (Array (Name × Name)) := do
  let some name := type.constName? | throwError "expected a flat record type"
  let env ← getEnv
  unless isStructure env name do throwError "expected a structure"
  withLocalDeclD `state type fun s =>
    (getStructureFields env name).mapM fun field => do
      let some proj := getProjFnForField? env name field | throwError "missing projection {field}"
      let value ← mkAppM proj #[s]
      unless ← isDefEq (← inferType value) (mkConst ``Nat) do
        throwError "expected Nat storage at {field}"
      return (field, proj)

/-- A literal list of the validated storage field names in declaration order. -/
elab "field_names " σ:ident : term => do
  let fields ← columns (← Term.elabType σ)
  mkListLit (mkConst ``String) (fields.toList.map fun f => mkStrLit f.1.toString)

private def resizeRecord (s : Expr) (σ : TSyntax `ident) (adding : Bool) : Term.TermElabM Expr := do
  let source ← instantiateMVars (← inferType s)
  let src ← columns source
  let type ← Term.elabType σ
  let dst ← columns type
  if adding then
    unless src.size ≤ dst.size do throwErrorAt σ "migration would drop storage fields"
  else
    unless dst.size ≤ src.size do throwErrorAt σ "projection requires the old slot prefix"
  let srcAddresses ← layoutNumber (source.constName! ++ `__fixedAddressMask)
  let dstAddresses ← layoutNumber (type.constName! ++ `__fixedAddressMask)
  let mut args := #[]
  for i in [:min src.size dst.size] do
    let (field, proj) := src[i]!
    unless field == dst[i]!.1 do
      throwErrorAt σ "slot {i} must retain field {field}, found {dst[i]!.1}"
    unless srcAddresses.testBit i == dstAddresses.testBit i do
      throwErrorAt σ "slot {i} must retain the type of field {field}"
    args := args.push (← mkAppM proj #[s])
  let ctor := getStructureCtor (← getEnv) type.constName!
  return mkAppN (mkConst ctor.name type.constLevels!)
    (args ++ Array.replicate (dst.size - src.size) (mkNatLit 0))

/-- Copy the entire existing prefix, explicitly zeroing added fields. -/
elab "extend_record " a:term:max &" to " σ:ident : term => do
  resizeRecord (← Term.elabTerm a none) σ true

/-- Recover the old state from the corresponding slots of any replacement. -/
elab "project_record " a:term:max &" to " σ:ident : term => do
  resizeRecord (← Term.elabTerm a none) σ false

namespace Timed

/-- Every runtime declaration published by the old image remains available.
    Header equality includes the output types and the view flag. Event
    equality includes every indexed flag. Constructors are deployment inputs,
    so a replacement may take different arguments. This relates interfaces,
    not the transition semantics of the two method bodies. -/
structure KeepsABI (earlier later : DSL.Fixed.Interface) : Prop where
  original : earlier.valid = true
  replacement : later.valid = true
  methods : ∀ h ∈ earlier.methods, h ∈ later.methods
  events : ∀ e ∈ earlier.events, e ∈ later.events

/-- Check the exact declarations. Validity rules out keeping a declaration
    while also adding a conflicting one with the same canonical signature. -/
theorem KeepsABI.checked {earlier later : DSL.Fixed.Interface}
    (original : earlier.valid = true) (replacement : later.valid = true)
    (methods : earlier.methods.all (fun h => decide (h ∈ later.methods)) = true)
    (events : earlier.events.all (fun e => decide (e ∈ later.events)) = true) :
    KeepsABI earlier later :=
  ⟨original, replacement,
    fun h mem => of_decide_eq_true (List.all_eq_true.mp methods h mem),
    fun e mem => of_decide_eq_true (List.all_eq_true.mp events e mem)⟩

/-- Preserve the entire declared error ABI, including errors not reached by
    either implementation. Full declarations rule out selector substitution,
    and catalogue validity excludes ambiguous or reserved selectors. -/
structure KeepsErrors (earlier later : List DSL.Fixed.ErrorDecl) : Prop where
  original : DSL.Fixed.ErrorDecl.catalogValid earlier = true
  replacement : DSL.Fixed.ErrorDecl.catalogValid later = true
  errors : ∀ e ∈ earlier, e ∈ later

theorem KeepsErrors.checked {earlier later : List DSL.Fixed.ErrorDecl}
    (original : DSL.Fixed.ErrorDecl.catalogValid earlier = true)
    (replacement : DSL.Fixed.ErrorDecl.catalogValid later = true)
    (errors : earlier.all (fun e => decide (e ∈ later)) = true) :
    KeepsErrors earlier later :=
  ⟨original, replacement,
    fun e mem => of_decide_eq_true (List.all_eq_true.mp errors e mem)⟩

end Timed
end FormalEVM.IR.Auto.Batch
