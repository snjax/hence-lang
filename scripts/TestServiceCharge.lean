import Lean.Elab.Term
import FormalEVM.IR.Auto.ServiceTransferFailure
import FormalEVM.IR.Auto.ServiceCallWordResult
import FormalEVM.IR.Auto.ServiceLiquidityPay

-- These call, failure and LP receipt rules must remain reusable after a
-- fee edit. The priced entry points import the rules in the other direction.
run_elab do
  if (← Lean.getEnv).contains `FormalEVM.DSL.SwapFee.read then
    throwError "payment replay depends on the exchange fee"

namespace TestServiceCharge
open FormalEVM IR.Auto IR.Auto.ServiceCharge World World.Execution

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

-- The continuation returns the first word saved below the return PC.
def block (shift : Nat) : EVM.Bytes :=
  [0x5f,0x5c,0x60,6,0x57,0,0x5b,0x5f,0x5f,0xfd] ++ List.replicate shift 0 ++
  [0x5b,0x63,0x23,0xb8,0x72,0xdd,0x60,224,0x1b,0x5f,0x52,0x60,68,0x52,0x33,
   0x60,4,0x52,0x30,0x60,36,0x52,0x60,32,0x5f,0x60,100,
   0x5b,0x5f,0x5f,0x5f,0x54,0x5a,0xf1,
   0x15,0x60,32,0x3d,0x10,0x17,0x5f,0x51,0x60,1,0x18,0x17,0x60,6,0x57,0x56,
   0x5b,0x5f,0x52,0x60,32,0x5f,0xf3]

def valid (shift : Nat) (c : EVM.Bytes) :=
  ServiceCollect.check c (10+shift) (37+shift) &&
  ServicePayout.check c 6 (37+shift) (42+shift) &&
  decide (60+shift ∈ EVM.jumpdests c)

example : valid 0 (block 0) && valid 17 (block 17) := by decide
example : [(12,0),(24,0x30),(28,0x33),(43,0xfa),(44,0x50),(57,9),(59,0),(60,0)].all
    (fun (pc,op) => !valid 0 ((block 0).set pc op)) = true := by decide

def simulate (shift : Nat) (child : EVM.Bytes) (gas : Nat) (depth := 0)
    (warm := true) (direct := false) (lock := 1) :=
  let j : State :=
    {ledger := {state := {current := fun _ _ => 400},
                code := fun a => if a = 400 then child else block shift}
     warm := fun _ => warm, warmSlot := fun _ _ => warm, depth}
  let p : Process :=
    {env := ⟨200,200,100,0,[],gas,false⟩,
     journal := {j with ledger := {j.ledger with state := {j.ledger.state with transient := fun _ _ => lock}}},
     cpu := ⟨10+shift,[77,60+shift,42,43],List.replicate 64 0⟩}
  let out := if direct then eval j p else
    outcome j p (37+shift) (42+shift) (60+shift) 77 400 [42,43] (eval j)
  out.map fun o => (o.exit,o.gasLeft,o.observed.length,o.pending.ledger.state.transient 200 0)

def token : EVM.Bytes := [96,1,95,82,96,32,95,243]

-- Compare the actual bytes with the continuation model at entry, gas and
-- reply boundaries, for both successful and refused children.
#guard [token,token.set 5 31,token.set 1 0,[],[0x41],[95,95,253]].all fun c =>
  [50,51,157,158,259,260,305,306,321,322,324,325,335,336].all fun gas =>
    decide (simulate 0 c gas (direct := true) = simulate 0 c gas)

-- The hot and cold layouts agree at the last funded gas unit. The
-- continuation can see both the caller's saved word and the retained gate.
#guard simulate 0 token 336 (direct := true) = simulate 0 token 336
#guard simulate 0 token 336 = some (.returned (EVM.write 32 42),0,1,1)
#guard simulate 0 token 335 = some (.exception,0,1,0)
#guard simulate 17 token 4836 (warm := false) (direct := true) =
    simulate 0 token 336

-- A refused call does not enter the child. Unsupported execution propagates
-- only if the child really runs. Other refusals roll back the gate.
#guard simulate 0 [0x41] 50 = some (.exception,0,0,0)
#guard simulate 0 [0x41] 306 (depth := 1024) = some (.reverted [],0,0,0)
#guard simulate 0 [0x41] 306 = none
#guard simulate 0 [95,95,253] 310 = some (.reverted [],0,1,0)
#guard simulate 0 [] 306 = some (.reverted [],0,1,0)
#guard simulate 0 [] 305 = some (.exception,0,1,0)
#guard simulate 0 (token.set 5 31) 322 = some (.reverted [],0,1,0)
#guard simulate 0 (token.set 1 0) 322 = some (.reverted [],0,1,0)

-- Return true exactly when the nested STATICCALL to the owner was refused.
def callback : EVM.Bytes :=
  [0x5f,0x5f,0x5f,0x5f,0x60,200,0x5a,0xfa,0x15,0x5f,0x52,0x60,32,0x5f,0xf3]

#guard simulate 0 callback 1000 (direct := true) = simulate 0 callback 1000
#guard simulate 0 callback 1000 = some (.returned (EVM.write 32 42),431,2,1)
#guard simulate 0 callback 1000 (direct := true) (lock := 0) = some (.reverted [],450,2,0)

end TestServiceCharge
