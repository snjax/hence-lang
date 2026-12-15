import FormalEVM.IR.Auto.Batch.TokenBudget

namespace TestTokenBudget
open FormalEVM IR.Auto DSL.Fixed World World.Execution
open FrameProof.Remote Batch Batch.Timed.Calls
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

def direct := StaticRead.Resume.direct 11 false
def balance : Request := ⟨400,TokenPeer.interface .balanceOf,[7]⟩
def allowance : Request := ⟨400,TokenPeer.interface .allowance,[7,9]⟩
def supply : Request := ⟨400,TokenPeer.interface .totalSupply,[]⟩

def code : EVM.Bytes :=
  [90,250,61,96,32,20,22,21,96,15,87,96,32,95,243,91,95,95,253]
def frame : Frame := ⟨200,200,100,0,[],0,true⟩
def journal : State :=
  {ledger := {state := {},code := fun a => if a = 200 then code else Token.code}}
def site (req : Request) : Process :=
  {env := frame, journal, cpu := ⟨0,argsFor req direct [], FrameProof.payload (encoded req)⟩}

def result (req : Request) (gas : Nat) :=
  (payment journal (site req) gas).map fun a =>
    (a.exit.success, EVM.read 32 (Calls.data a.exit), a.gasLeft, a.observed.length)

-- Grant plateaus at multiples of 64. There is no tax at zero.
example : [0,1,63,64,126,127].map Reserve.inverse = [0,1,63,65,127,129] := by decide
-- A high SSTORE threshold is distinct from actual consumption.
example : Reserve.localCost 100 2301 10 = 2301 := by decide
example : Reserve.localCost 100 2301 2240 = 2340 := by decide
-- Only the child minimum must be forwarded, not the suffix. The guard
-- variant is part of the verified site and changes the requested budget.
example : Reserve.call 2602 2301 100 27 1000 = 4939 := by decide
example : queryBudget balance.method (.jump 17) 5 = 4933 := by decide
example : queryBudget supply.method (.direct 10 true) 5 = 2714 := by decide
example : checkedRead code (EVM.jumpdests code) 0 15 direct = true := by decide
example : checkedRead code (EVM.jumpdests code) 0 15 (.direct 11 true) = false := by decide

def required (r : Request) := queryBudget r.method direct 5

example : [balance,allowance,supply].map required = [4911,5005,2715] := by decide

-- Smoke test of the actual parent and token interpreters at both sides
-- of the bound. Native execution is only used for these concrete runs.
-- The two storage getters are limited by the grant. The metadata getter
-- exhausts the parent budget exactly at RETURN.
example : [balance,allowance,supply].map (fun r => result r (required r)) =
    [some (true,0,4,1),some (true,0,5,1),some (true,10^24,0,1)] := by native_decide
example : [balance,allowance,supply].map (fun r => result r (required r - 1)) =
    [some (false,0,4,1),some (false,0,5,1),some (false,0,0,1)] := by native_decide

end TestTokenBudget
