import ir.Code
import amm.Programs

namespace IR
open Dispatch
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
namespace V1
def plan : UnitCode := irFrom "ir/uniswap.plan"
def runtime := fetch (blocksFrom "ir/uniswap.runtime.hex" "all") 0
def creation := fetch (blocksFrom "ir/uniswap.creation.hex" "all") 0
def previous := fetch (blocksFrom "dispatch/uniswap.runtime.hex" "all") 0
def previousCreation := fetch (blocksFrom "dispatch/uniswap.creation.hex" "all") 0

theorem runtime_emitted : plan.runtime = runtime := by rfl
theorem creation_emitted : plan.creation = creation := by rfl
theorem runtime_identical : runtime = previous := by rfl
theorem creation_identical : creation = previousCreation := by rfl

theorem same_cost {α : Type} (cost : List Nat → α) :
    cost plan.runtime = cost previous ∧ cost plan.creation = cost previousCreation := by
  rw [runtime_emitted, creation_emitted, runtime_identical, creation_identical]
  exact ⟨rfl,rfl⟩
end V1
namespace Pool
def plan : UnitCode := irFrom "ir/curve.plan"
def runtime := fetch (blocksFrom "ir/curve.runtime.hex" "all") 0
def creation := fetch (blocksFrom "ir/curve.creation.hex" "all") 0
def previous := fetch (blocksFrom "dispatch/curve.runtime.hex" "all") 0
def previousCreation := fetch (blocksFrom "dispatch/curve.creation.hex" "all") 0

theorem runtime_emitted : plan.runtime = runtime := by rfl
theorem creation_emitted : plan.creation = creation := by rfl
theorem runtime_identical : runtime = previous := by rfl
theorem creation_identical : creation = previousCreation := by rfl

theorem same_cost {α : Type} (cost : List Nat → α) :
    cost plan.runtime = cost previous ∧ cost plan.creation = cost previousCreation := by
  rw [runtime_emitted, creation_emitted, runtime_identical, creation_identical]
  exact ⟨rfl,rfl⟩
end Pool
end IR
