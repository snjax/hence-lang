import FormalEVM.IR.Auto.ServiceQuery

namespace TestServiceQuery
open FormalEVM IR.Auto IR.Auto.ServiceQuotes World World.Execution

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

-- A relocated block. Reject a changed selector, target load, call kind,
-- return-size threshold, saved-PC swap and final return.
def snippet : EVM.Bytes :=
  [0,0,0,0x5b,0x63,0x70,0xa0,0x82,0x31,0x60,224,0x1b,0x5f,0x52,0x30,0x60,4,0x52,
   0x60,32,0x5f,0x60,36,0x5f,0x5f,0x54,0x5a,0xfa,0x15,0x60,32,0x3d,0x10,0x17,
   0x60,49,0x57,0x90,0x56,0x5b,0x5f,0x52,0x60,32,0x5f,0xf3,0x5b,0x90,0x56,
   0x5b,0x5f,0x5f,0xfd]

example : balance snippet 3 39 46 49 = true := by
  unfold balance QuoteReplay.balancePath
  rw [show EVM.methodID DSL.Exchange.query.method.canonical = 0x70a08231 from Market.Request.balanceSelector]
  decide

example : [(8,0x30),(25,0x5c),(27,0xf1),(30,31),(37,0x91),(45,0xfd)].all
    (fun (pc,op) => !balance (snippet.set pc op) 3 39 46 49) = true := by
  unfold balance QuoteReplay.balancePath
  rw [show EVM.methodID DSL.Exchange.query.method.canonical = 0x70a08231 from Market.Request.balanceSelector]
  decide

def quote (peer : EVM.Bytes) (gas : Nat) (depth := 0) (warm := false)
    (d := DSL.Exchange.Direction.ethToToken) (e := DSL.Exchange.Exact.input) :=
  let j : State :=
    {ledger := {state := {current := fun _ _ => 400}, balance := fun _ => 100, code := fun _ => peer}
     warm := fun _ => warm, warmSlot := fun _ _ => warm, depth}
  let p : Process :=
    {env := ⟨200,200,100,0,[],gas,true⟩, journal := j, cpu := ⟨3,[10,53,39],[]⟩}
  let r : QuoteReplay.Route := ⟨"sample",d,e,⟨0,0⟩,53,61⟩
  (assessment j p 400 r 10 39 46 49).map fun o => (o.exit,o.gasLeft,o.observed.length)

-- Cold preparation and account access cost 2141 + 2602. ABI rejection
-- needs 32 more gas. Declining at depth adds no nested observation.
example : quote [] 4774 1024 = some (.exception,0,0) := by rfl
example : quote [] 4775 1024 = some (.reverted [],0,0) := by rfl
example : quote [] 4775 = some (.reverted [],0,1) := by rfl
example : quote [0x41] 6000 = none := by rfl

-- Reserve = 200. The first word matters even when the peer returns a tail.
def response (size : UInt8 := 32) : EVM.Bytes := [96,200,95,82,96,size,95,243]
example : quote (response 31) 4791 = some (.reverted [],0,1) := by rfl
example : quote (response 32) 4958 = some (.exception,0,1) := by rfl
example : quote (response 32) 4959 = some (.returned (EVM.write 32 18),0,1) := by rfl
example : quote (response 33) 4962 = some (.returned (EVM.write 32 18),0,1) := by rfl
example : quote (response 32) 459 (warm := true) = some (.returned (EVM.write 32 18),0,1) := by rfl
example : quote (response 32) 4965 (d := .tokenToEth) (e := .output) =
    some (.returned (EVM.write 32 23),0,1) := by rfl

example : quote (response 32) 4959 (d := .tokenToEth) =
    some (.returned (EVM.write 32 4),0,1) := by rfl
example : quote (response 32) 4965 (e := .output) =
    some (.returned (EVM.write 32 6),0,1) := by rfl

-- A full word on REVERT fails the ABI guard. Successful zero is instead
-- refused by pricing, after the guard and restoration of both reserves.
example : quote [96,32,95,253] 4783 = some (.reverted [],0,1) := by rfl
example : quote [96,32,95,243] 4916 = some (.exception,0,1) := by rfl
example : quote [96,32,95,243] 4917 = some (.reverted [],0,1) := by rfl

-- The peer's unsupported execution is visible only once entered. A lock,
-- short argument, nonzero value or zero amount must not reach it.
def call (args : EVM.Bytes) (value lock : Nat) (gas := 6000) :=
  let j : State :=
    {ledger := {state := {current := fun _ _ => 400, transient := fun _ _ => lock},
                balance := fun _ => 100, code := fun _ => [0x41]}}
  let r : QuoteReplay.Route := ⟨"sample",.ethToToken,.input,⟨1,12⟩,53,61⟩
  let f : Frame := ⟨200,200,100,value,[0,0,0,1] ++ args,gas,false⟩
  (receipt j f {mode := .high, methods := [r.entry]} 400 r 3 39 46).map fun o =>
    (o.exit,o.observed.length)

example : call (EVM.write 32 1) 0 0 = none := by rfl
example : call (EVM.write 32 1) 0 1 119 = some (.exception,0) := by rfl
example : call (EVM.write 32 1) 0 1 120 = some (.reverted [],0) := by rfl
example : call (EVM.write 31 1) 0 0 = some (.reverted [],0) := by rfl
example : call (EVM.write 32 1) 1 0 = some (.reverted [],0) := by rfl
example : call (EVM.write 32 0) 0 0 = some (.reverted [],0) := by rfl

end TestServiceQuery
