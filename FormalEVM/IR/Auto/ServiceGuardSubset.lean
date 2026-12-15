import FormalEVM.IR.Auto.ServiceDecoder

/-! A generated guard sequence may reorder, share or repeat conditions.
    Inclusion suffices to recover a required sequence from any passing run. -/
namespace FormalEVM.IR.Auto.ServiceReplay
open World.Execution

theorem passes.iff_all {d : Snapshot} {gs : List Guard} :
    passes d gs ↔ ∀ g ∈ gs, g.holds d := by
  induction gs with
  | nil => simp [passes]
  | cons g gs ih => simp [passes,ih]

theorem passes.subset {d : Snapshot} {tested required : List Guard}
    (h : passes d tested) (sub : required ⊆ tested) : passes d required :=
  iff_all.mpr fun g mem => iff_all.mp h g (sub mem)

end FormalEVM.IR.Auto.ServiceReplay
