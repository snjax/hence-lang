import FormalEVM.IR.Auto.Batch.FundedInputs

namespace FormalEVM.TestFundedInputs
open World World.Execution IR.Auto.Batch IR.Auto.ServiceReplay

private def sender : Address := 50
private def target : Address := 100
private def world (code : Bytes) (funds := 100007) : State :=
  {ledger := {
    state := {}
    balance := fun a => if a = sender then funds else 0
    code := fun a => if a = target then code else []}}

private def tx : ValueReplay.Transaction :=
  {deploy := none, sender, target, input := [], limit := 50000, used := 21004, now := 123,
   result := .reverted [], logs := [], children := [], value := 7, price := 2,
   balances := [(sender,57999),(target,0)]}

private def observe (j : State) :=
  (j.ledger.balance sender,j.ledger.balance target,j.ledger.nonce sender,
   j.ledger.state.current target 0,j.ledger.state.timestamp.val)

private def replay (j : State) (txs : List ValueReplay.Transaction) :=
  (FundedInputs.requests txs >>= driveJournal j).map fun (qs,k) =>
    (qs.map (fun (q : RecordedCall) => (observe q.entry,q.frame.gas,q.receipt.exit)), observe k)

private def agrees (j : State) (t : ValueReplay.Transaction) : Bool :=
  match ValueReplay.checkTx [] [sender,target] j t with
  | .ok (k, some (.frame paid f a _ _)) =>
    replay j [t] == some ([(observe paid,f.gas,a.exit)],observe k)
  | _ => false

-- The sender spends its full balance at entry, yet remains alive. REVERT
-- restores the value transfer and charges only the gas actually consumed.
private def revertCode : Bytes := [0x5f,0x5f,0xfd]
#guard agrees (world revertCode) tx
#guard replay (world revertCode) [tx,{tx with limit := 28000,now := 124}] == some
  ([((0,7,1,0,123),29000,.reverted []),((1992,7,1,0,124),7000,.reverted [])],
    (15991,0,1,0,124))
#guard replay (world revertCode) [tx,tx] == none
#guard replay (world revertCode 100006) [tx] == none
#guard replay (world revertCode 99999) [{tx with value := 0}] == none

-- One dirty slot restored to zero earns a capped refund only on success.
private def reset : Bytes := [0x60,1,0x5f,0x55,0x5f,0x5f,0x55]
#guard agrees (world (reset ++ [0])) {tx with
  result := .returned [], used := 34568, balances := [(sender,30864),(target,7)]}
#guard agrees (world (reset ++ revertCode)) {tx with
  used := 43213, balances := [(sender,13581),(target,0)]}
-- Running out of gas charges the limit and rolls back msg.value.
#guard agrees (world [0x5f]) {tx with
  limit := 21001, used := 21001, result := .exception, balances := [(sender,58005),(target,0)]}
#guard agrees (world [0]) {tx with
  price := 0, input := [0,1], result := .returned [],
  used := 21020, balances := [(sender,100000),(target,7)]}

-- Claimed outputs never drive execution. An invalid envelope is rejected.
#guard replay (world revertCode) [{tx with used := 1,balances := [],result := .exception}] ==
  replay (world revertCode) [tx]
#guard (FundedInputs.request {tx with deploy := some 0}).isNone
#guard (FundedInputs.request {tx with input := [0,1], limit := 21019}).isNone
#guard (FundedInputs.request {tx with limit := 2^64}).isNone
#guard (FundedInputs.request {tx with price := EVM.modulus}).isNone
#guard (FundedInputs.request {tx with target := 1}).isNone
#guard replay (world revertCode) [{tx with sender := target, value := 0, price := 0}] == none

-- Account and slot repetitions incur 10500. The SLOAD costs 100
-- plus two for PUSH0. Losing the key changes gas but not output.
private def readCode : Bytes := [0x5f,0x54,0]
private def readTx := {tx with
  access := [(100,[0,0]),(100,[0])],
  used := 31602, result := .returned [], balances := [(sender,36796),(target,7)]}
#guard agrees (world readCode) readTx
#guard !agrees (world readCode) {readTx with access := [(100,[1,1]),(100,[1])]}
#guard !agrees (world readCode) {readTx with access := [(100,[0])]}
#guard (FundedInputs.request {readTx with limit := 31499}).isNone
#guard (FundedInputs.request {readTx with limit := 31500}).isSome
#guard (FundedInputs.request {readTx with access := [(2^160,[])]}).isNone

end FormalEVM.TestFundedInputs
