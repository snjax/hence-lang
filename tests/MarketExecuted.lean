import Hence.Market.BookFrames

/-! The same exact keys can cover a valid and an out-of-range entry.
    Include a successful nested query even though its parent reverts. -/
namespace Hence.Market.Replay.Book.Tests
open IR.Auto IR.Auto.ServiceReplay World World.Execution Proof

private def owner : Address := 30
private def sender : Address := 20
private def peer : Address := 40

-- STATICCALL totalSupply() at owner. Revert after the child returns.
-- Deliberately keep unexecuted CREATE and DELEGATECALL in the peer image.
private def host : Bytes :=
  [0x63,0x18,0x16,0x0d,0xdd,0x5f,0x52,0x5f,0x5f,0x60,4,0x60,28,
    0x60,30,0x5a,0xfa,0x50,0x5f,0x5f,0xfd,0xf0,0xf4]

private def entry (nested : Bool) (amount : Nat) (expected : Bool) := Id.run do
  let who := [sender.val]
  let j : State := {ledger := {
    state := {}
    code := fun a => if a == owner then code else if a == peer then host else []
    balance := fun a => if a == owner then amount else 0}}
  let site := fun a => (⟨a,[],j.ledger.code a,0,0,project j a,[]⟩ : Bundle.Item)
  let roots := [site owner]
  let plan := site peer :: roots
  let target := if nested then peer else owner
  let some i := Request.funded sender target 0 (EVM.write 4 0x18160ddd) 100000 0 0 | return false
  let some ([q],_) := driveJournal j [i] | return false
  let success := Exit.returned (EVM.write 32 0)
  let receipt := if nested then
      q.receipt.exit == .reverted [] && q.receipt.observed.map (·.exit) == [success]
    else q.receipt.exit == success
  return receipt && ready who sender && ServiceRoots.inPlan plan i &&
    covers who roots [] [q] && ambient roots [q] == expected &&
    check who roots plan [] j [i] == expected

#guard !Coverage.accepts host && !Funds.noDelegate host && Funds.noDelegate code
#guard [true,false].all (fun nested =>
  entry nested (EVM.modulus-1) true && entry nested EVM.modulus false)

-- An LP update, a local leaf and a read of the updated allowance.
-- The CREATE-capable peer stays installed outside the plan.
private def localBatch := Id.run do
  let j : State := {ledger := {
    state := {}
    code := fun a => if a == owner then code else if a == peer then host else
      if a == 50 then [0x00] else []
    balance := fun a => if a == sender then 300000 else 0}}
  let site := fun a => (⟨a,[],j.ledger.code a,0,0,project j a,[]⟩ : Bundle.Item)
  let roots := [site owner]
  let plan := site 50 :: roots
  let who := [sender.val,peer.val]
  let admit := budgeted who roots plan [] j
  let free := preflight who roots plan []
  let call := fun target data => Request.funded sender target 0 data 100000 1 0
  let some approve := call owner
    (EVM.write 4 0x095ea7b3 ++ EVM.write 32 peer.val ++ EVM.write 32 23) | return false
  let some leaf := call 50 [] | return false
  let some read := call owner
    (EVM.write 4 0xdd62ed3e ++ EVM.write 32 sender.val ++ EVM.write 32 peer.val) | return false
  let some foreign := call peer [] | return false
  let paid := [approve,leaf,read]
  let unpaid := paid.map fun i => {i with fee := none}
  let batch := paid ++ unpaid
  let some (qs,k) := driveJournal j batch | return false
  return ready who sender && !free paid && free unpaid && admit batch && !admit (batch ++ [leaf]) &&
    !admit [foreign] && !admit [{approve with frame := {approve.frame with codeAt := peer}}] &&
    !budgeted [sender.val] roots plan [] j paid && batch.all (ServiceRoots.inPlan plan) &&
    qs.length == 6 && qs.all (fun q => q.receipt.observed.isEmpty && q.receipt.exit.success) &&
    qs.getLast?.map (·.receipt.exit) == some (.returned (EVM.write 32 23)) &&
    covers who roots [] qs && k.ledger.balance sender < j.ledger.balance sender

#guard localBatch

-- Forward allowance(sender, spender) and then revert. The spender occurs
-- only in calldata. The same selector exercises both key discovery rules.
private def allowance (token nested : Bool) := Id.run do
  let forward : Bytes := [0x36,0x5f,0x5f,0x37,0x5f,0x5f,0x36,0x5f,
    0x60,30,0x5a,0xfa,0x50,0x5f,0x5f,0xfd]
  let body := if token then Token.code else code
  let j : State := {ledger := {
    state := {}
    code := fun a => if a == owner then body else if a == peer then forward else []}}
  let roots : List Bundle.Item := if token then [] else [⟨owner,[],body,0,0,project j owner,[]⟩]
  let tokens := if token then [owner] else []
  let target := if nested then peer else owner
  let data := EVM.write 4 0xdd62ed3e ++ EVM.write 32 sender.val ++ EVM.write 32 51
  let some i := Request.funded sender target 0 data 100000 0 0 | return false
  let some ([q],_) := driveJournal j [i] | return false
  let agrees := fun who expected =>
    checkFrames who roots tokens 1024 j i == expected && covers who roots tokens [q] == expected
  return (if nested then q.receipt.exit == .reverted [] &&
      q.receipt.observed.map (·.exit) == [.returned (EVM.write 32 0)]
    else q.receipt.exit == .returned (EVM.write 32 0)) &&
    agrees [sender.val,51] true && agrees [sender.val] false && agrees [51] false &&
    (!nested || !checkFrames [sender.val,51] roots tokens 1 j i)

#guard [true,false].all fun token => allowance token true && allowance token false

end Hence.Market.Replay.Book.Tests
