import FormalEVM.IR.Auto.Batch.AddressExtension

namespace FormalEVM.IR.Auto.Batch
open Lean Meta Elab

elab "pair_names " σ:ident : term => tableNames σ true
elab "pair_fields " σ:ident : term =>
  return (← inspectAddressLayout (← Term.elabType σ) true).fields

elab "pair_reserved " σ:ident : term =>
  return mkNatLit (← inspectAddressLayout (← Term.elabType σ) true).reserved

elab "extend_pair_record " a:term:max &" to " σ:ident : term => copyTableRecord a σ true true
elab "project_pair_record " a:term:max &" to " σ:ident : term => copyTableRecord a σ false true

namespace PairHistory

abbrev Reserved {α : Type} := @AddressTail.Reserved α

theorem reserved {α : Type} {slots fields : α → List Nat} {count : Nat}
    (book : α → Nat → Nat)
    (layout : ∀ a, slots a = AddressTail.encode (fields a ++ List.replicate count 0) (book a)) :
    Reserved slots fields count :=
  AddressTail.reserved book layout

end PairHistory
end FormalEVM.IR.Auto.Batch
