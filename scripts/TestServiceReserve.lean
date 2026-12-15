import FormalEVM.IR.Auto.ServiceReserveFailure

namespace TestServiceReserve
open FormalEVM IR.Auto.ServiceReserve World World.Execution

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

-- Real query at 0. The continuation is JUMPDEST STOP so we can observe the
-- lock at the return point, before any settlement or release.
def block : EVM.Bytes :=
  [0x5b,0x63,0x70,0xa0,0x82,0x31,0x60,224,0x1b,0x5f,0x52,0x30,0x60,4,0x52,
   0x60,32,0x5f,0x60,36,0x5f,0x5f,0x54,0x5a,0xfa,0x15,0x60,32,0x3d,0x10,0x17,
   0x60,50,0x57,0x90,0x56,
   0x60,1,0x5f,0x5d,0x61,0,48,0x90,0x61,0,0,0x56,0x5b,0,0x5b,0x5f,0x5f,0xfd]

def site : Site := ⟨36,48⟩

example : check block 0 site = true := by decide
example : [(37,0),(39,0x55),(43,0x91),(46,1),(47,0),(48,0)].all
    (fun (pc,op) => !check (block.set pc op) 0 site) = true := by decide
example : check (block.set 42 50) 0 ⟨36,50⟩ = false := by decide

def process (peer : EVM.Bytes) (gas : Nat) (readOnly : Bool) (depth : Nat) (warm : Bool) : Process :=
  let j : State :=
    {ledger := {state := {current := fun _ _ => 400},
                code := fun a => if a = 400 then peer else block}
     warm := fun _ => warm, warmSlot := fun _ _ => warm, depth}
  {env := ⟨200,200,100,0,[],gas,readOnly⟩, journal := j, cpu := ⟨36,[20,11],[]⟩}

def simulate (peer : EVM.Bytes) (gas : Nat) (readOnly := false) (depth := 0)
    (warm := false) (direct := false) :=
  let p := process peer gas readOnly depth warm
  let j := p.journal
  let result := if direct then eval j p else outcome j p 400 0 site 20 [11]
  result.map fun o => (o.exit,o.gasLeft,o.observed.length,o.pending.ledger.state.transient 200 0)

def peer : EVM.Bytes := [96,200,95,82,96,32,95,243]

-- At the threshold the raw execution and prediction agree, including
-- retained lock and observation. Cold slot and account add 4500 gas.
example : simulate peer 4920 (direct := true) = simulate peer 4920 := by rfl
example : simulate peer 4920 = some (.returned [],0,1,1) := by rfl
example : simulate peer 4919 = some (.exception,0,1,0) := by rfl
example : simulate peer 420 (warm := true) = some (.returned [],0,1,1) := by rfl

-- Static, insufficient gas and excessive depth must all prevent the
-- unsupported child from running. A failed ABI check rolls back the lock.
example : simulate [0x41] 4897 (readOnly := true) = some (.exception,0,0,0) := by rfl
example : simulate [0x41] 121 = some (.exception,0,0,0) := by rfl
example : simulate [0x41] 4897 (depth := 1024) = some (.reverted [],0,0,0) := by rfl
example : simulate [0x41] 4897 = none := by rfl
example : simulate [] 4897 = some (.reverted [],0,1,0) := by rfl
example : simulate [] 4896 = some (.exception,0,1,0) := by rfl

open IR.Auto ServiceReserveHistory

-- Compare the full receipts, including the restored journal and the child's
-- exact exit, to a continuation that would be undefined if ever reached.
def checkedReply (program : EVM.Bytes) (gas : Nat) (outer : Exit) (inner : Exit)
    (expected : DSL.Reply) : Prop :=
  let p := process program gas false 0 false
  let call := ServiceQuoteResult.readReserve p.journal p 400 0 site 20 [11] (fun _ _ => none)
  call = eval p.journal p ∧
    call.map (fun o => (o.exit,o.observed.map (·.exit))) = some (outer,[inner]) ∧
    answer inner = .abi expected

-- Empty and nonempty short returns, revert with data, and a static write.
-- In the final pair only the caller's gas available after the child differs.
example : checkedReply [96,31,95,243] 4905 (.reverted []) (.returned (List.replicate 31 0))
    .malformed := ⟨rfl,rfl,rfl⟩
example : checkedReply [96,1,95,253] 10000 (.reverted []) (.reverted [0]) .reverted :=
  ⟨rfl,rfl,rfl⟩
example : checkedReply [95,95,85] 10000 (.reverted []) .exception .reverted :=
  ⟨rfl,rfl,rfl⟩
example : checkedReply [] 4896 .exception (.returned []) .malformed := ⟨rfl,rfl,rfl⟩
example : checkedReply [] 4897 (.reverted []) (.returned []) .malformed := ⟨rfl,rfl,rfl⟩

-- A full word does reach the unknown continuation. Gas and depth failures
-- before entry have no child to classify.
example : PeerCall.result (.returned (List.replicate 32 0)) = some 0 := by rfl
example : let p := process peer 4920 false 0 false
          ServiceQuoteResult.readReserve p.journal p 400 0 site 20 [11] (fun _ _ => none) = none := by rfl

end TestServiceReserve
