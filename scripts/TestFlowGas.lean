import FormalEVM.ThreePool.LocalGas

namespace TestFlowGas
open FormalEVM EVM IR IR.Auto IR.Auto.Batch IR.Auto.Batch.Timed IR.Auto.FrameProof
open ThreePool ThreePool.LocalGas DSL.ThreePool
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

-- Check all selected rows, including added local methods from modified DSL.
def groups := [(admin,writesChecked.map (·.val)),(applying,applyChecked.map (·.val)),
  (scheduled,proposalChecked.map (·.val)),(freezeA,freezeChecked.map (·.val)),
  (changeA,scheduleChecked.map (·.val))]
#eval groups
example : groups.all (fun (indices,table) => match table with
  | some rows => rows.length == indices.length && rows.all (fun r => r.body > 0 && r.frame > r.body)
  | none => false) = true := by native_decide

-- Alter an actual method's lock and the first instruction after the lock.
-- The second edit does not affect the cost function, but fails byte replay.
def altered : Bool := Id.run do
  let d::_ := pick methods admin | return false
  let tr::_ := writes | return false
  let tag := FixedEntry.tag d.header
  let some m := plan.methods.find? (·.tag == tag) | return false
  let pc := Bucket.body m.pc d.header.size
  let validate (c : Bytes) := FrameProof.check c plan (jumpdests c) tag d.header.size tr
  let price (c : Bytes) := Calls.priceLocal c plan d.header tr 0
  let lock := code.set pc 0x5f
  let body := code.set (pc+4) 0xfe
  return validate code && (price code).isSome && !validate lock && (price lock).isNone &&
    !validate body && (price body).isSome

example : altered = true := by native_decide
example : Flow.localLimit (.branch 2 .revert (.store .done)) = some (10+22100) := by decide +kernel
example : Flow.localLimit (.branch 2 .done (.memory [])) = none := by decide +kernel
example : Emit.limit 0 [.mstore,.mstore,.logFrom 2 1] =
    Emit.limit 0 [.mstore,.mstore] + 375 + 2*375 + 8*32 := by decide +kernel

#print axioms writesChecked
#print axioms proposalChecked
#print axioms freezeChecked
#print axioms scheduleChecked
#print axioms applyChecked
#print axioms FrameProof.Prefix.bounded
#print axioms FrameProof.BoundedReceipt.runs
end TestFlowGas
