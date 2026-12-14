import FormalEVM.World.CallLink
import FormalEVM.Exchange.Payment

open FormalEVM.World FormalEVM.World.Calls FormalEVM.World.Execution
#print axioms Stipend.effects
#print axioms Send.Site.execute
#print axioms Send.Site.checked
#print axioms Send.balances
#print axioms Send.conserved
#print axioms Send.storage
#print axioms Send.logs
#print axioms FormalEVM.Exchange.Payment.child
#print axioms FormalEVM.Exchange.Payment.entered
#print axioms FormalEVM.Exchange.Payment.declined
#print axioms FormalEVM.Exchange.Payment.forbidden

namespace SendTest
private def payer : Address := 100
private def recipient : Address := 200
private def parent : Bytes := [0xf1,0x15,0x60,6,0x57,0,0x5b,0x5f,0x5f,0xfd]
private def journal (code : Bytes) (depth : Nat) : State :=
  {ledger := {state := {},balance := fun who => if who = payer then 7 else 0,
              code := fun who => if who = payer then parent else if who = recipient then code else []}
   depth}
private def call (code : Bytes) (n gas depth : Nat) (ro : Bool) : Process :=
  {env := ⟨payer,payer,300,0,[],gas,ro⟩
   cpu := ⟨0,[0,recipient.val,n,0,0,0,0],[]⟩
   journal := journal code depth}

example (code : Bytes) (n gas depth : Nat) (ro : Bool) :
    Send.Site (call code n gas depth ro) recipient n [] ∧
    Send.Guard (image (call code n gas depth ro)) 0 6 :=
  Send.site (p := call code n gas depth ro) (c := parent) (pc := 0) (dst := 6)
    (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl (by decide)

example : Send.scanSite parent 0 7 = false := by decide +kernel

private def check (code : Bytes) (n : Nat) (ro := false) (depth := 0) (gas := 42000) :=
  (eval (journal code depth) (call code n gas depth ro)).map fun a =>
    (a.exit,gas-a.gasLeft,a.pending.ledger.balance payer,a.pending.ledger.balance recipient,
     a.pending.ledger.state.logs.length,a.observed.length)

-- Empty recipient, zero-amount call, nonzero static violation, depth and balance refusal.
#guard check [] 5 == some (.returned [],34316,2,5,0,1)
#guard check [] 0 true == some (.returned [],2616,7,0,0,1)
#guard check [] 5 true == some (.exception,42000,7,0,0,0)
#guard check [] 5 false 1024 == some (.reverted [],34321,7,0,0,0)
#guard check [] 8 == some (.reverted [],34321,7,0,0,0)
-- Parent OOG at CALL, then exactly one gas short of the success continuation.
#guard check [] 5 false 0 36599 == some (.exception,36599,7,0,0,0)
#guard check [] 0 false 0 2615 == some (.exception,2615,7,0,0,1)
-- STOP, PUSH0 at zero gas, successful LOG0, reverted LOG0 and SSTORE sentry.
#guard check [0] 0 == some (.returned [],2616,7,0,0,1)
#guard check [0x5f,0] 0 == some (.reverted [],2621,7,0,0,1)
#guard check [0x5f,0x5f,0xa0,0] 5 == some (.returned [],9695,2,5,1,1)
#guard check [0x5f,0x5f,0xa0,0x5f,0x5f,0xfd] 5 == some (.reverted [],9704,7,0,0,1)
#guard check [0x5f,0x5f,0x55] 5 == some (.reverted [],11621,7,0,0,1)
#guard check [0x5f,0x5f,0x5d] 5 == some (.returned [],9420,2,5,0,1)
-- Unsupported operations never count as an observed EVM failure.
#guard check [0xff] 5 == none
end SendTest
