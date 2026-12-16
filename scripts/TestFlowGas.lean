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
example : Flow.localLimit (.branch 2 .done (.memory [])) = some 10 := by decide +kernel
example : Flow.localLimit (.branch 2 .done (.memory [.step .mstore, .deny 0])) =
    some (10+6+10) := by decide +kernel
-- A priced memory path must not hide a sibling with an unknown bound.
example {k : Kernel} (unknown : k.limit = none) :
    Flow.localLimit (.branch 2 (.memory []) (.invoke k 0 .done)) = none := by
  simp [Flow.localLimit, unknown]
example : Emit.limit 0 [.mstore,.mstore,.logFrom 2 1] =
    Emit.limit 0 [.mstore,.mstore] + 375 + 2*375 + 8*32 := by decide +kernel

-- Reuse the existing ThreePool proof with header-selected return conventions.
def headerProposals := Calls.widthHeaderEstimates
  (Calls.widthHeaderSchedule (indices:=scheduled) entries rfl allTags
    (by rw [destinations]; verify_guard_paths) proposalMeaning)
example : headerProposals.map (·.val) = proposalChecked.map (·.val) := by native_decide

-- A pair and an unpaired argument have different strides and prices.
example : WidthGuard.size [⟨.pair 4 36,160⟩,⟨68,160⟩] = 13 + 9 ∧
    WidthGuard.cap [⟨.pair 4 36,160⟩,⟨68,160⟩] = 34 + 25 := by decide +kernel

-- Two method bodies in one table. The first stops, the second returns true.
-- Exercise both the held and probe paths without requiring another router.
def mixedReplies (held : Bool) : Bool := Id.run do
  let empty : DSL.Fixed.Endpoint Unit := DSL.Fixed.action "empty" [] fun s _ => .done {state:=s}
  let ack : DSL.Fixed.Endpoint Unit := DSL.Fixed.ackAction "ack" [] fun s _ => .done {state:=s}
  let ds := [empty,ack]
  let tags := ds.map fun d => FixedEntry.tag d.header
  let gate : Bytes := [91,80,52,96,56,87]
  let guardOps : Bytes := if held then [96,1,95,93,95,95,93] else [95,95,93]
  let first := gate ++ guardOps ++ [0]
  let c := first ++ gate ++ guardOps ++ [96,1,95,82,96,32,95,243]
  let p : Bucket.Plan := {mode:=.low, methods:=[
    ⟨FixedEntry.tag empty.header,0⟩, ⟨FixedEntry.tag ack.header,first.length⟩]}
  let trace : WidthGuard.Trace := ⟨[],.done⟩
  let valid := fun code rows => verifyHeaders WidthGuard.checkHeader code p (jumpdests code)
    rows tags [trace,trace]
  let prices := ds.map fun d =>
    (Calls.priceLocal c p d.header trace.flow 0 (WidthGuard.acknowledges d.header)).map (·.body)
  let wrong := {ack with header := {ack.header with outputs := []}}
  let unsupported := {empty with header := {empty.header with outputs := [.scalar .uint]}}
  return valid c ds && !valid (c.set (c.length-7) 0) ds &&
    !valid c [empty,wrong] && !valid c [unsupported,ack] && prices == [some 104,some 120]

example : mixedReplies true && mixedReplies false := by native_decide

#print axioms headerProposals
#print axioms writesChecked
#print axioms proposalChecked
#print axioms freezeChecked
#print axioms scheduleChecked
#print axioms applyChecked
#print axioms FrameProof.Prefix.bounded
#print axioms FrameProof.BoundedReceipt.runs
end TestFlowGas
