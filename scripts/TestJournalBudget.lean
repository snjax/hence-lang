import Hence.IR.Auto.JournalBudget

/-! Fee reservations across multiple senders and rolled-back value transfers. -/
namespace Hence.Tests.JournalBudget
open World World.Execution IR.Auto.ServiceReplay

def start (a b : Nat) : State :=
  {ledger := {state := {}
              balance := fun x => if x = 20 then a else if x = 21 then b else 0
              code := fun x => if x = 51 then [0x5f,0x5f,0xfd] else []}}

def calls := [
  Request.funded 20 50 7 [] 50000 2 0,
  Request.funded 21 51 9 [1] 32000 3 0 [(21,[42])],
  Request.funded 20 52 5 [] 25000 1 0].filterMap id

def actual (a b : Nat) := (driveJournal (start a b) calls).map fun (qs,k) =>
  (qs.map (fun (q : RecordedCall) => q.receipt.exit.success), k.ledger.balance 20, k.ledger.balance 21)

#guard calls.map Budget.maximum == [100007,96009,25005]
#guard Budget.check (start 125012 96009) calls
#guard !Budget.check (start 125012 96008) calls
#guard !Budget.check (start 125011 96010) calls
#guard actual 125012 96009 == some ([true,false,true],62000,20049)
#guard actual 125012 96008 == none
-- Spare funds at sender 21 cannot sponsor 20. Unused gas from the first
-- call does fund the third in actual execution, making the bound sufficient.
#guard actual 125011 96010 == some ([true,false,true],61999,20050)

def call (payer : Address) (n : Nat) (ro := false) : Request :=
  {frame := ⟨50,50,payer,n,[],70000,ro⟩}

def contractSender : State :=
  {ledger := {state := {},balance := fun _ => 99,code := fun x => if x == 20 then [0] else []}}

-- Value alone, calls to be discarded, a free sender with code, and
-- zero-price transactions requiring a live EOA and a fresh opening.
#guard Budget.check (start 4 0) [{call 20 4 with keep := false}]
#guard !Budget.check (start 4 0) [{call 20 4 with keep := false},call 20 1]
#guard !Budget.check (start 4 0) [call 20 1 true]
#guard Budget.check contractSender [call 20 0 true]
#guard !Budget.check contractSender [call 20 1]
#guard !Budget.check (start 0 0) [{call 20 0 with fee := some 0}]
#guard (Request.funded 20 50 0 [] 21000 0 0).any fun r =>
  Budget.check (start 0 0) [r] && !Budget.check contractSender [r] &&
  !Budget.check (start 0 0) [{r with keep := false}]

-- An inbound transfer is never counted as an opening grant to its recipient.
#guard !Budget.check (start 2 0) [{frame := ⟨21,21,20,2,[],70000,false⟩},call 21 2]

end Hence.Tests.JournalBudget
