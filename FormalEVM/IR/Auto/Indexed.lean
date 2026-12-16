import FormalEVM.IR.Auto.Linear

namespace FormalEVM.IR.Auto
open EVM Region StaticABI

/-- A closed lookup table with an explicit length check at every arm
    whose selector might equal a padded short input. Missing selectors,
    bad lengths and payment all land at the same revert block. -/
structure Indexed (α : Type) (d : DSL.Contract) (c : Bytes) extends GuardedArms α d c where
  mode : Bucket.Mode
  fixed : fail = Bucket.miss
  checked : Bucket.prefixOK c ⟨mode, rows.map entry, none, .indexed⟩ = true
  bounded : Bucket.bounded ⟨mode, rows.map entry, none, .indexed⟩ 6 = true

theorem Indexed.routePost {α d c l} (post : Postcondition) (r : Indexed α d c)
    (handlers : ∀ k, Handles d c l post (r.method k) (bodyPC (r.entry k) (size (r.method k))) (fun _ => []))
    (types : ∀ k, RejectsDirty c (r.method k) (bodyPC (r.entry k) (size (r.method k))) false) :
    Auto.Routed d l c post := by
  refine r.toGuardedArms.routePost post ?_ handlers types
  intro i
  refine ⟨_,Bucket.prefixCost r.checked r.bounded i,?_⟩
  simpa only [Bucket.target,Bucket.select,lookup,List.find?_map,Option.map_map,
    Function.comp_def,Bucket.absent,Bucket.rejectPC,Option.isSome_none,Option.getD_none,
    Bool.false_eq_true,↓reduceIte,ite_self,r.fixed] using Bucket.routePrefix i r.checked

theorem Indexed.runtime {α d c l} (r : Indexed α d c)
    (handlers : ∀ k, Handler d c l (r.method k) (bodyPC (r.entry k) (size (r.method k))))
    (types : ∀ k, RejectsDirty c (r.method k) (bodyPC (r.entry k) (size (r.method k))) false) :
    Runtime d l c := by
  refine r.routePost (Named d l c) ?_ types
  intro k
  exact Handles.named r.valid (r.names k) (handlers k)

end FormalEVM.IR.Auto
