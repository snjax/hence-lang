import FormalEVM.IR.Auto.Batch.AddressLayout
import FormalEVM.IR.Auto.Batch.AddressTail

/-! Indexed fields can be declared anywhere. Physical layout is the
scalar prefix, its reserved zero slots, then the address table. -/
namespace FormalEVM.IR.Auto.Batch
open Lean Meta Elab

def tableNames (σ : Ident) (pairs : Bool) : Term.TermElabM Expr := do
  let layout ← inspectAddressLayout (← Term.elabType σ) pairs
  let names := layout.columns.toList.map fun f => mkStrLit f.1.toString
  mkListLit (mkConst ``String) (names ++ List.replicate layout.reserved (mkStrLit ""))

/-- Copy all declared fields, in declaration order. Migration may only
consume a previously reserved slot, projection forgets the new suffix. -/
def copyTableRecord (a : Term) (σ : Ident) (adding pairs : Bool) : Term.TermElabM Expr := do
  let s ← Term.elabTerm a none
  let src ← inspectAddressLayout (← instantiateMVars (← inferType s)) pairs
  let type ← Term.elabType σ
  let dst ← inspectAddressLayout type pairs
  let (old, new) := if adding then (src, dst) else (dst, src)
  unless src.columns.size + src.reserved == dst.columns.size + dst.reserved do
    unless pairs do
      throwErrorAt σ "the address book must retain the same scalar prefix length"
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

elab "address_names " σ:ident : term => tableNames σ false
elab "address_fields " σ:ident : term =>
  return (← inspectAddressLayout (← Term.elabType σ) false).fields

elab "address_reserved " σ:ident : term =>
  return mkNatLit (← inspectAddressLayout (← Term.elabType σ) false).reserved

elab "extend_address_record " a:term:max &" to " σ:ident : term => copyTableRecord a σ true false
elab "project_address_record " a:term:max &" to " σ:ident : term => copyTableRecord a σ false false

namespace AddressTail
open EVM FrameProof

/-- Empty names are reserved zero slots. Only a suffix of such slots can
be claimed by later declarations. The physical width must remain unchanged. -/
def retains : List String → List String → Bool
  | [], [] => true
  | old :: os, new :: ns =>
    if old.isEmpty then (os.all String.isEmpty && os.length == ns.length)
    else old == new && retains os ns
  | _, _ => false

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

end AddressTail
end FormalEVM.IR.Auto.Batch
