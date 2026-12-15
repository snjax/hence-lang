import FormalEVM.IR.Auto.Batch.TokenPlan

namespace TestTokenMoveBudget
open FormalEVM IR.Auto DSL.Fixed World World.Execution
open FrameProof.Remote Batch Batch.Timed.Calls
set_option maxRecDepth 16000

def code : EVM.Bytes :=
  [90,241,21,96,26,87,91,61,96,32,24,96,26,87,95,81,96,1,24,96,26,87,91,86,91,0,91,95,95,253]
def frame : Frame := ⟨200,200,100,0,[],0,false⟩

def books (sender allowance : Nat) (account : Address) (slot : Nat) :=
  if account ≠ 400 then 0 else
  if slot = Token.balanceSlot sender then 10^24 else
  if slot = Token.allowanceSlot sender 200 then allowance else 0

def simulate (method : Token.Method) (sender allowance : Nat) (args : List Nat) :=
  let req : Request := ⟨400,TokenPeer.interface method,args⟩
  let cells : Accounts := {original := books sender allowance, current := books sender allowance}
  let j : State := {ledger := {state := cells, code := fun a => if a = 200 then code else Token.code}}
  let p : Process :=
    {env := frame, journal := writeTransient j frame.owner 0 1, cpu :=
      ⟨0,FrameProof.Remote.Token.stack req .strict 24 [],FrameProof.payload (encoded req)⟩}
  let funding := estimate [.move req.method .strict, .localPath 1 1]
  (funding.bind (payment j p)).map fun o =>
    let st := o.pending.ledger.state
    (o.exit.success, o.observed.length, st.current 400 (Token.balanceSlot sender), st.current 400 (Token.balanceSlot 33),
      st.current 400 (Token.allowanceSlot sender 200),st.logs.length)

example : FrameProof.Remote.Token.check .strict code (EVM.jumpdests code) 0 26 24 = true := by decide
example : [AbiCall.Ack.direct,.strict,.optional 1,.shared 1 2].map
    (fun m => (moveBudget m 1, moveBudget m 1000)) =
    [(37649,38143),(37649,38173),(37649,38205),(37649,38216)] := by decide
-- Backwards pricing picks the larger of the grant and the cost plus
-- continuation at each call, even for a mixed list of different sites.
def plan : List FuelStep := [
  .localPath 100 2301,
  .read (TokenPeer.interface .balanceOf) (.direct 11 false),
  .move (TokenPeer.interface .transferFrom) .strict,
  .localPath 104 104]
example : estimate plan = some 42651 := by decide
example : estimate [] 47 = some 47 := by decide
example : estimate (plan ++ [.move (TokenPeer.interface .approve) .strict]) = none := by decide
example : estimate [.read (TokenPeer.interface .transfer) (.jump 19)] = none := by decide
example : estimate [.read { TokenPeer.interface .balanceOf with outputs := [.scalar .bool] }
    (.direct 11 false)] = none := by decide
example : estimate [.read { TokenPeer.interface .balanceOf with inputs := [.scalar .uint] }
    (.direct 11 false)] = none := by decide
example : estimate [.move { TokenPeer.interface .transfer with «view» := true } .strict] = none := by decide

-- Tight grant threshold for the conservative child cap. A particular
-- transfer may of course use less than this universal upper bound.
example : let available := moveBudget .strict 1 - 2602 - 1
          available - available / 64 < Token.MaxGas.reserve := by decide

-- Native execution of real parent and token bytes, including a fresh
-- destination slot, the finite allowance update and a reverted child.
example : simulate .transfer 200 0 [33,12] = some (true,1,10^24-12,12,0,1) := by native_decide
example : simulate .transferFrom 7 14 [7,33,12] = some (true,1,10^24-12,12,2,1) := by native_decide
example : simulate .transferFrom 7 11 [7,33,12] = some (false,1,10^24,0,11,0) := by native_decide
example : simulate .transfer 200 0 [200,12] = some (true,1,10^24,0,0,1) := by native_decide

end TestTokenMoveBudget
