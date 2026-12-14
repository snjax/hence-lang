import FormalEVM.IR.Auto.Progress

namespace TestRemoteBudget
open FormalEVM IR.Auto IR.Auto.Coverage DSL.Fixed World World.Execution
open FrameProof.Remote
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def groups : List (Group Unit) :=
  [⟨[1,4],.remote (fun _ => True)⟩,⟨[2],.query (fun _ => True) []⟩,
   ⟨[3,4],.sequence (fun _ => True)⟩]
example : (List.range 5).map (remoteEligible groups) = [false,true,false,false,false] := by decide

-- GAS STATICCALL, strict one-word guard, return the word or revert.
def code : EVM.Bytes :=
  [90,250,21,96,24,87,61,96,32,24,96,24,87,95,81,144,86,
   91,95,82,96,32,95,243,91,95,95,253]

def req : Request := ⟨400,⟨"value",[],[.scalar .uint],true⟩,[]⟩
def frame : Frame := ⟨200,200,100,0,[],0,true⟩
def journal (peer : EVM.Bytes) (warm : Bool) (depth : Nat) : State :=
  {ledger := {state := {}, code := fun a => if a = 200 then code else peer}
   warm := fun _ => warm, depth}
def site (j : State) : Process :=
  {env := frame, journal := j, cpu := ⟨0,operands req 17 [],FrameProof.payload (encoded req)⟩}

-- A full-world equality for every budget, warm/cold state, depth and peer.
theorem measured (peer : EVM.Bytes) (warm : Bool) (depth : Nat) :
    let j := journal peer warm depth
    payment j (site j) = readBill j (site j) 400 req 17 [] := by
  intro j
  apply Checkpoint.eq (f:=frame) (held:=false)
  have point : Point j frame false 0 (operands req 17 []) (encoded req ++ [])
      (project j frame.owner) (site j) :=
    ⟨rfl,rfl,(congrArg (·.ledger) (patch_project j frame.owner)).symm,rfl,rfl⟩
  exact ⟨⟨rfl,rfl,rfl,by decide⟩,rfl,rfl,rfl,rfl,
    point.callSite (by rfl) (by decide) (by decide),24,by rfl⟩

example : readCheck code (EVM.jumpdests code) 0 24 17 = true := by decide
-- An altered length check and a non-JUMPDEST continuation are rejected.
example : readCheck (code.set 8 31) (EVM.jumpdests (code.set 8 31)) 0 24 17 = false := by decide
example : readCheck code (EVM.jumpdests code) 0 24 18 = false := by decide

def bill (peer : EVM.Bytes) (warm := false) (depth := 0) :=
  let j := journal peer warm depth
  readBill j (site j) 400 req 17 []

def result (price : Payment) (gas : Nat) :=
  (price gas).map fun a => (a.exit,a.gasLeft,a.observed.length)

-- Cold fee 2602. Depth refusal does not create a child observation.
example : result (bill [] false 1024) 2622 = some (.exception,0,0) := by rfl
example : result (bill [] false 1024) 2623 = some (.reverted [],0,0) := by rfl
example : result (bill []) 2601 = some (.exception,0,0) := by rfl

-- Empty success has the wrong width. The rejection path costs 42.
example : result (bill [0]) 2643 = some (.exception,0,1) := by rfl
example : result (bill [0]) 2644 = some (.reverted [],0,1) := by rfl
example : result (bill [96,33,95,243]) 2655 = some (.reverted [],0,1) := by rfl

-- A reverting child uses 4, then the status check and refusal use 21.
def revert : EVM.Bytes := [95,95,253]
example : result (bill revert) 2626 = some (.exception,0,1) := by rfl
example : result (bill revert) 2627 = some (.reverted [],0,1) := by rfl

-- Return a zero word. Child uses 8, the guard uses 53, then 11 for RETURN.
def answer : EVM.Bytes := [96,32,95,243]
example : result (bill answer) 2673 = some (.exception,0,1) := by rfl
example : result (bill answer) 2674 = some (.returned (EVM.write 32 0),0,1) := by rfl
example : result (bill answer true) 174 = some (.returned (EVM.write 32 0),0,1) := by rfl

-- A child can observe the EIP-150 grant. A parent budget of 2730
-- leaves 128 after the cold access, of which 126 reach the child.
def reportGas : EVM.Bytes := [90,95,82,96,32,95,243]
example : result (bill reportGas) 2730 = some (.returned (EVM.write 32 124),49,1) := by rfl
example : result (bill reportGas) 2731 = some (.returned (EVM.write 32 125),50,1) := by rfl

-- Exhausting the budget exactly does not imply out of gas.
example : ¬ Short (journal answer false 0) frame false (bill answer) 2674 := by
  intro h
  obtain ⟨_,ran⟩ := h.exhausts
  have eq : result (bill answer) 2674 = some (.returned (EVM.write 32 0),0,1) := by rfl
  rw [result,ran] at eq
  cases eq

-- COINBASE is unsupported in this frame model. No fabricated outcome.
example : bill [0x41] false 0 3000 = none := by rfl
example : ¬ Short (journal [0x41] false 0) frame false (bill [0x41]) 3000 := by
  intro h
  obtain ⟨_,ran⟩ := h.exhausts
  rw [show bill [0x41] false 0 3000 = none by rfl] at ran
  contradiction

end TestRemoteBudget
