import FormalEVM.IR.Auto.InferRows
import FormalEVM.IR.Auto.ActionTable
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
set_option maxHeartbeats 12000000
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

-- Candidate families are selected by the computations or events used
-- directly by their bodies. The independent entry proof checks the partition.
def readRows := infer_rows methods using storage views_with []
  without_refs [Pool.amp,Pool.quote,Pool.one,Pool.surplus]
def fields : List (Surface.FieldRead Pool) :=
  infer_reads (FrameProof.pick methods readRows) using storage

def admin := infer_rows methods using storage actions_with [commit] without_refs [Pool.funds,Pool.pay]
def applying := infer_rows methods using storage actions_with [emit]
  without_refs [Pool.amp,Pool.redeem,Events.queueFee,Events.queueOwner]
def scheduled := infer_rows methods using storage actions_with [emit,Math.add] without_refs [Pool.amp,Pool.redeem]
def updates := infer_updates methods selecting (admin ++ applying ++ scheduled) using storage

def quoteA := infer_rows methods using storage views_with [Pool.amp] without_refs [Pool.supply]
def changeA := infer_rows methods using storage actions_with [Events.ramp] without_refs []
def freezeA := infer_rows methods using storage actions_with [Events.stop] without_refs []
def virtualRows := infer_rows methods using storage views_with [Math.getD_mem] without_refs []
def estimateRows := infer_rows methods using storage views_with [Math.estimate] without_refs []
def singleRows := infer_rows methods using storage views_with [Pool.one] without_refs []
def singleWriteRows := infer_rows methods using storage actions_with [Pool.one] without_refs []
def depositRows := infer_rows methods using storage actions_with [Math.mint] without_refs []
def imbalanceRows := infer_rows methods using storage actions_with [Math.burn] without_refs []
def tradeRows := infer_rows methods using storage actions_with [Math.exchange] without_refs []
def removeRows := infer_rows methods using storage actions_with [Events.withdraw] without_refs []

def depositPlan := infer_deposit methods selecting depositRows using storage
  with_kernels DSL.ThreePool.Math.ramp, DSL.ThreePool.Math.getD_mem, DSL.ThreePool.Math.mint
def tradePlan := infer_exchange methods selecting tradeRows using storage
  with_kernels DSL.ThreePool.Math.ramp, DSL.ThreePool.Math.norm, DSL.ThreePool.Math.gross
def payoutPlan := infer_payout methods selecting removeRows using storage

def ampPlan := infer_kernel methods selecting (quoteA ++ changeA ++ freezeA)
  using storage with_fn DSL.ThreePool.Math.ramp

def virtualPlans := infer_mixed_queries methods selecting virtualRows using storage
  kernels [DSL.ThreePool.Math.ramp, DSL.ThreePool.Math.getD]

def estimatePlans := infer_choice_queries methods selecting estimateRows using storage
  kernels [DSL.ThreePool.Math.ramp, DSL.ThreePool.Math.getD]

def singlePlan := infer_indexed_payout methods selecting (singleRows ++ singleWriteRows) using storage
  kernels [DSL.ThreePool.Math.ramp, DSL.ThreePool.Math.getD, DSL.ThreePool.Math.solveY]

def unbalancedPlan := infer_imbalance methods selecting imbalanceRows using storage
  with_kernels DSL.ThreePool.Math.ramp, DSL.ThreePool.Math.burn

def quoteRows := infer_rows methods using storage views_with [Pool.quote] without_refs []
def quotePlan := infer_queries methods selecting quoteRows using storage
  kernels [DSL.ThreePool.Math.ramp, DSL.ThreePool.Math.getDy]

def surplusRows := infer_rows methods using storage views_with [Pool.surplus] without_refs []
def donationRows := infer_rows methods using storage actions_with [commit,Pool.funds] without_refs []
def remoteRows := surplusRows ++ donationRows
def sequenceRows := infer_rows methods using storage actions_with [commit,Pool.pay] without_refs []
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
