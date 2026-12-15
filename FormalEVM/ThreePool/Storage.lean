import FormalEVM.IR.Auto.InferImbalance
import FormalEVM.IR.Auto.InferDeposit
import FormalEVM.IR.Auto.InferProduct
import FormalEVM.IR.Auto.InferIndexedPayout
import FormalEVM.IR.Auto.InferExchange
import FormalEVM.IR.Auto.InferChoiceQueries
import FormalEVM.IR.Auto.InferPayout
import FormalEVM.IR.Auto.InferMixedQueries
import FormalEVM.IR.Auto.InferQueries
import FormalEVM.IR.Auto.InferCalls
import FormalEVM.IR.Auto.InferKernel
import FormalEVM.IR.Auto.InferSeries
import FormalEVM.IR.Auto.InferReads
import FormalEVM.IR.Auto.InferUpdates
import FormalEVM.DSL.ThreePool.Contract

/-! The logical layout and derived getter plan precede code generation.
There is no dependency on router, runtime or certificates. -/
namespace FormalEVM.ThreePool
open IR.Auto DSL.ThreePool
set_option maxHeartbeats 3600000
set_option maxRecDepth 64000

-- Row order is physical slot order. A source view may select a subset
-- of these names in any order.
named_storage slotNames, storage (a : Pool) := [
  "coinX" => a.coins.x, "coinY" => a.coins.y, "coinZ" => a.coins.z,
  "rawX" => a.balances.x, "rawY" => a.balances.y, "rawZ" => a.balances.z,
  "fee" => a.fee, "admin_fee" => a.adminFee,
  "owner" => a.owner, "token" => a.token,
  "initial_A" => a.initialA, "future_A" => a.futureA,
  "initialTime" => a.initialTime, "futureTime" => a.futureTime,
  "admin_actions_deadline" => a.feeDeadline,
  "transfer_ownership_deadline" => a.ownerDeadline,
  "future_fee" => a.futureFee, "future_admin_fee" => a.futureAdminFee,
  "future_owner" => a.futureOwner,
  "killed" => if a.killed then 1 else 0, "killDeadline" => a.killDeadline]

def slot (name : String) := slotNames.idxOf name

/-- Infer public projections from the Fixed views in declaration order. -/
def fields : List (Surface.FieldRead Pool) := infer_reads (methods.drop 24) using storage

/-- Static actions, including the snapshot fields that feed an event. -/
def admin : List Nat := [15,18,22,23]
def applying : List Nat := [14,17]
def scheduled : List Nat := [13,16]
def updates := infer_updates methods selecting (admin ++ applying ++ scheduled) using storage

def quoteA := [0]
def changeA := [11]
def freezeA := [12]
def ampPlan := infer_kernel methods selecting (quoteA ++ changeA ++ freezeA)
  using storage with_fn DSL.ThreePool.Math.ramp

def virtualPlans := infer_mixed_queries methods selecting [1] using storage
  kernels [DSL.ThreePool.Math.ramp, DSL.ThreePool.Math.getD]

def estimatePlans := infer_choice_queries methods selecting [2] using storage
  kernels [DSL.ThreePool.Math.ramp, DSL.ThreePool.Math.getD]

def singlePlan := infer_indexed_payout methods selecting [9,10] using storage
  kernels [DSL.ThreePool.Math.ramp, DSL.ThreePool.Math.getD, DSL.ThreePool.Math.solveY]

def unbalancedPlan := infer_imbalance methods selecting [8] using storage
  with_kernels DSL.ThreePool.Math.ramp, DSL.ThreePool.Math.burn

def quoteRows := [4,5]
def quotePlan := infer_queries methods selecting quoteRows using storage
  kernels [DSL.ThreePool.Math.ramp, DSL.ThreePool.Math.getDy]

def remoteRows : List Nat := [19,21]
def sequenceRows := [20]
def seriesPlans := infer_series methods selecting (remoteRows ++ sequenceRows) using storage

/-- The compiler infers each external helper on the same symbolic layout,
including every supported coin index. -/
def externalCalls := [
  infer_call (fun s _ _ => s.supply) using storage,
  infer_call Pool.issue using storage,
  infer_call Pool.redeem using storage,
  infer_call (fun s c i _ => s.funds c i) using storage for_indices 3,
  infer_call Pool.pay using storage for_indices 3,
  infer_call Pool.collect using storage for_indices 3]

theorem slotCount (a : Pool) : (storage a).length = slotNames.length := rfl

end FormalEVM.ThreePool
