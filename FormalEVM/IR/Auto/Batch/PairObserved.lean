import FormalEVM.IR.Auto.Batch.PairScope
namespace FormalEVM.IR.Auto.Batch.PairScope
open EVM DSL.Fixed
variable {σ : Type} {ds : List (Endpoint σ)} {r w : List Nat} {qs obs : List Request}

/-- Check the allowance domain for the sender, value and calldata of every recorded call. -/
def Contains (ds : List (Endpoint σ)) (r w : List Nat) (qs obs : List Request) :=
  ∀ f, project f ∈ obs → Within ds r w qs f

theorem containsOfAll (h : (collect ds r w (obs.map probe)).all
    (collect ds r w (qs.map probe)).contains = true) : Contains ds r w qs obs := by
  intro f mem k used
  have member : k ∈ collect ds r w (obs.map probe) :=
    List.mem_flatMap.mpr ⟨probe (project f), List.mem_map_of_mem mem, used⟩
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h _ member)
end FormalEVM.IR.Auto.Batch.PairScope
