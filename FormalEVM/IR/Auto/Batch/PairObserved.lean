import FormalEVM.IR.Auto.Batch.PairScope
namespace FormalEVM.IR.Auto.Batch.PairScope
open EVM DSL.Fixed
variable {σ : Type} {ds : List (Endpoint σ)} {r w : List Nat} {qs obs : List Request}

/-- Check the allowance domain for the sender, value and calldata of every recorded call. -/
def Contains (ds : List (Endpoint σ)) (r w : List Nat) (qs obs : List Request) :=
  ∀ f, project f ∈ obs → Within ds r w qs f

theorem contains_iff : Contains ds r w qs obs ↔
    collect ds r w (obs.map probe) ⊆ collect ds r w (qs.map probe) := by
  constructor
  · intro covered k mem
    obtain ⟨call, known, used⟩ := List.mem_flatMap.mp mem
    obtain ⟨q, member, rfl⟩ := List.mem_map.mp known
    exact covered (probe q).frame member used
  · intro sub f mem k used
    exact sub (List.mem_flatMap.mpr ⟨probe (project f), List.mem_map_of_mem mem, used⟩)

/-- Every domain covering these requests includes all keys of the inferred domain.
    The criterion is dispatch and argument decoding, even when a call reverts. -/
def Minimal (ds : List (Endpoint σ)) (r w : List Nat) (qs obs : List Request) :=
  Contains ds r w qs obs ∧ ∀ other, Contains ds r w other obs →
    collect ds r w (qs.map probe) ⊆ collect ds r w (other.map probe)

theorem minimal : Minimal ds r w qs qs :=
  ⟨contains_iff.mpr (fun _ mem => mem), fun _ h => contains_iff.mp h⟩

theorem containsOfAll (h : (collect ds r w (obs.map probe)).all
    (collect ds r w (qs.map probe)).contains = true) : Contains ds r w qs obs := by
  apply contains_iff.mpr
  intro k member
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h _ member)
end FormalEVM.IR.Auto.Batch.PairScope
