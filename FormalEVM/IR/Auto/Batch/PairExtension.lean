import FormalEVM.IR.Auto.Batch.AddressLayout
import FormalEVM.IR.Auto.Batch.AddressTail

/-! The two tables can be declared anywhere. Physical layout is the
scalar prefix, its reserved zero slots, then the address table. -/
namespace FormalEVM.IR.Auto.Batch
open Lean Meta Elab

elab "pair_names " σ:ident : term => do
  let layout ← inspectAddressLayout (← Term.elabType σ) true
  let names := layout.columns.toList.map fun f => mkStrLit f.1.toString
  mkListLit (mkConst ``String) (names ++ List.replicate layout.reserved (mkStrLit ""))

elab "pair_fields " σ:ident : term =>
  return (← inspectAddressLayout (← Term.elabType σ) true).fields

elab "pair_reserved " σ:ident : term =>
  return mkNatLit (← inspectAddressLayout (← Term.elabType σ) true).reserved

/-- Copy both complete tables, in declaration order. Migration may only
consume a previously reserved slot, projection forgets the new suffix. -/
private def copyPairRecord (a : Term) (σ : Ident) (adding : Bool) : Term.TermElabM Expr := do
  let s ← Term.elabTerm a none
  let src ← inspectAddressLayout (← instantiateMVars (← inferType s)) true
  let type ← Term.elabType σ
  let dst ← inspectAddressLayout type true
  let (old, new) := if adding then (src, dst) else (dst, src)
  unless src.columns.size + src.reserved == dst.columns.size + dst.reserved do
    throwErrorAt σ "the pair layout must retain the same scalar prefix length"
  unless old.columns.size ≤ new.columns.size do
    throwErrorAt σ "a declared field cannot become a reserved slot"
  let mut args := #[]
  for (field, proj, ty) in src.columns, (target, _, other) in dst.columns,
      i in [:old.columns.size] do
    unless field == target do
      throwErrorAt σ "slot {i} must retain field {field}, found {target}"
    unless (← isDefEq ty other) && src.addressMask.testBit i == dst.addressMask.testBit i do
      throwErrorAt σ "slot {i} must retain the type of field {field}"
    args := args.push (← mkAppM proj #[s])
  for i in [old.columns.size:new.columns.size] do
    let (field, _, ty) := new.columns[i]!
    unless (← isDefEq ty (mkConst ``Nat)) && !new.addressMask.testBit i do
      throwErrorAt σ "reserved slot for {field} must become a Nat field"
    if adding then args := args.push (mkNatLit 0)
  let ctor := getStructureCtor (← getEnv) type.constName!
  return mkAppN (mkConst ctor.name type.constLevels!) args

elab "extend_pair_record " a:term:max &" to " σ:ident : term => copyPairRecord a σ true
elab "project_pair_record " a:term:max &" to " σ:ident : term => copyPairRecord a σ false

namespace PairHistory
open EVM FrameProof

/-- Every physical cell reserved before the address table is zero, for
every represented state, including the state just before an upgrade. -/
def Reserved {α : Type} (slots fields : α → List Nat) (count : Nat) : Prop :=
  ∀ a s, Fits slots a s → ∀ i < count, s.current ((fields a).length + i) = 0

theorem reserved {α : Type} {slots fields : α → List Nat} {count : Nat}
    (book : α → Nat → Nat)
    (layout : ∀ a, slots a = AddressTail.encode (fields a ++ List.replicate count 0) (book a)) :
    Reserved slots fields count := by
  intro a s fit i hi
  rw [congrFun fit _, overlay, layout, AddressTail.readScalar _ _ (by simp [hi]),
    List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]
  simp [hi]

end PairHistory
end FormalEVM.IR.Auto.Batch
