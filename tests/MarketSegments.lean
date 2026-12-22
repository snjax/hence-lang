import Hence.Market.NextSeries

/-! Compare generated receipts with an independent journal, including
    speculative LP writes, access warming and the SSTORE stipend guard. -/
namespace Hence.Market.Replay.Next.Tests
open IR.Auto IR.Auto.ServiceReplay World World.Execution
set_option maxRecDepth 60000
set_option maxHeartbeats 3000000

private def owner : Address := 500
private def helper : Address := 501
private def sender : Address := 100
private def spender : Address := 101
private def receiver : Address := 102
private def who := [owner.val,helper.val,sender.val,spender.val,receiver.val]
private def root : Proof.Bundle.Item := ⟨owner,[],code,0,0,{},[]⟩
private def peer : Proof.Bundle.Item := ⟨helper,[],[0],0,0,{},[]⟩
private def strict := series who [root] []
private def full := mixed who [root] [root,peer] []

private def start : State := {ledger := {
  state := {current := fun a k =>
    if a == owner && (k == 1 || k == LP.units sender.val) then 100 else 0}
  balance := fun _ => 1000000
  code := fun a => if a == owner then code else [0]}}

private def call (m : Exchange.Method) (args : List Nat := []) : Request :=
  let payload := EVM.write 4 (Exchange.entry m).tag ++ args.flatMap (EVM.write 32)
  {frame := ⟨owner,owner,sender,0,payload,100000,false⟩,opening := some {}}

private def credit := call .approve [spender.val,9]
private def send := call .transfer [receiver.val,7]
private def spend := {(call .transferFrom [sender.val,receiver.val,9]) with frame.sender := spender}

private def requests :=
  [call .setup [helper.val],call .name,call .symbol,call .decimals,
   call .factoryAddress,call .tokenAddress,call .totalSupply,call .balanceOf [sender.val],
   call .allowance [sender.val,spender.val],send,credit,spend]

private def same (xs : List Request) : Bool := Id.run do
  let some (some (qs,z)) := strict start xs | return false
  let some (rs,k) := driveJournal start xs | return false
  let slots := [0,1,Exchange.factorySlot,LP.units sender.val,LP.units receiver.val,
    LP.limit sender.val spender.val]
  return qs.length == xs.length && qs.length == rs.length &&
    (qs.zip rs).all (fun (q,r) => q.receipt.exit == r.receipt.exit &&
      q.receipt.gasLeft == r.receipt.gasLeft && q.receipt.observed == r.receipt.observed &&
      q.after.logs == r.after.logs && q.after.refund == r.after.refund &&
      slots.all (fun n => q.after.current n == r.after.current n && q.after.warm n == r.after.warm n)) &&
    slots.all (fun n => z.ledger.state.current owner n == k.ledger.state.current owner n)

private def twelve : Bool := Id.run do
  let some (some (qs,z)) := strict start requests | return false
  let balance := z.ledger.state.current owner
  return same requests && qs.length == 12 && qs.all (·.receipt.exit.success) &&
    balance (LP.units sender.val) == 84 && balance (LP.units receiver.val) == 16 &&
    balance (LP.limit sender.val spender.val) == 0

-- A failed transferFrom checks the allowance after debiting and crediting.
private def rollback : Bool := Id.run do
  let bad := call .transfer [2^160,1]
  let xs := [spend,{credit with keep := false},spend,{send with frame.readOnly := true},
    bad,call .approve [],{send with frame.value := 1},{send with frame.gas := 114}]
  let some (some (qs,z)) := strict start xs | return false
  let deny := Exit.reverted []
  return same xs && qs.map (·.receipt.exit) ==
    [deny,.returned (EVM.write 32 1),deny,.exception,deny,deny,deny,.exception] &&
    z.ledger.state.current owner (LP.units sender.val) == 100 &&
    z.ledger.state.current owner (LP.units receiver.val) == 0

-- At the warm no-op SSTORE the minimum is 2301. The charge for that
-- instruction and the remaining path is only 100 + 19 + 1775.
private def stipend : Bool := Id.run do
  let warm := {(call .approve [spender.val,0]) with opening := some {warmSlot := fun _ _ => true}}
  let some (some ([q],_)) := strict start [warm] | return false
  let enough := warm.frame.gas - q.receipt.gasLeft + 407
  let xs := [{warm with frame.gas := enough-1},{warm with frame.gas := enough}]
  let some (some ([low,ok],_)) := strict start xs | return false
  return same xs && low.receipt.exit == .exception && low.receipt.gasLeft == 0 &&
    ok.receipt.exit.success && ok.receipt.gasLeft == 407

private def admission : Bool := Id.run do
  let external := {credit with frame.owner := helper,frame.codeAt := helper}
  let foreign := {external with frame.owner := 999,frame.codeAt := 999}
  let unknown := {credit with frame.data := [255,255,255,255]}
  let some (some ([a,b,c],_)) := full start [credit,external,spend] | return false
  return [a,b,c].all (·.receipt.exit.success) && (strict start [external]).isNone &&
    (full start [foreign]).isNone && (full start [unknown]).isSome &&
    (full start [{external with frame.codeAt := owner}]).isNone &&
    (full start [{external with frame.value := 1000001}]).isNone

-- A dispatch miss must leave a receipt and permit the next request.
-- Sweep all buckets with and without a suffix at the gas boundary.
private def misses : Bool := Id.run do
  let withData := fun bs => {credit with frame.data := bs}
  let unknown := withData [1,2,3]
  if !(same [credit,unknown,spend]) then return false
  if (Series.denied plan owner start (withData [])).isSome then return false
  if !plan.methods.all (fun m =>
    (Series.denied plan owner start (withData (EVM.write 4 m.tag))).isNone) then return false
  for bs in [[1],[1,2],[1,2,3]] ++ (List.range 31).flatMap (fun n =>
      [EVM.write 4 n, EVM.write 4 n ++ List.replicate 96 255]) do
    let i := withData bs
    let cost := IR.GatedBucket.fee plan i.frame + 5
    let xs := [cost-1,cost,cost+1].map fun gas => {i with frame.gas := gas}
    let some (some ([low,exactFee,high],_)) := strict start xs | return false
    if !(same xs && low.receipt.exit == .exception && exactFee.receipt.exit == .reverted [] &&
        exactFee.receipt.gasLeft == 0 && high.receipt.gasLeft == 1) then return false
  return true

example : misses = true := by native_decide
example : twelve = true := by native_decide
example : rollback = true := by native_decide
example : stipend = true := by native_decide
example : admission = true := by native_decide

end Hence.Market.Replay.Next.Tests
