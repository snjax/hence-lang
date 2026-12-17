import FormalEVM.World.LocalCreate

/-! Cancun CREATE boundaries. Expected costs below are independent of the
    implementation. See ethereum/execution-specs, forks/cancun/vm,
    instructions/system.py (generic_create) and interpreter.py (process_create_message). -/
namespace TestLocalCreate
open FormalEVM World World.Execution

-- First CREATE address of a deployed parent, cross-checked against Anvil.
private def parent : Address := 0x5fbdb2315678afecb367f032d93f642f64180aa3
private def child : Address := 0xa16e02e87b7454126e5e10d957a927a7f5b5d2be
private def frame : Frame := ⟨parent, parent, 12, 0, [], 96002, false⟩
private def initial (nonce : Nat := 1) (occupied : Nat := 0) (image : Bytes := []) : State :=
  let old := fun (a : Address) (slot : Nat) => if a == child && slot == 7 then 99 else 0
  {ledger := {
    state := {current := old, original := old}
    balance := fun a => if a == parent then 10 else if a == child then 3 else 0
    nonce := fun a => if a == parent then nonce else if a == child then occupied else 0
    code := fun a => if a == parent then [0xf0] else if a == child then image else []}}

-- At CREATE the initcode is already in paid memory. Keep one unrelated
-- stack item and stale return data to check the resumption boundary.
private def input (init : Bytes) (j : State := initial) (budget : Nat := 64000) : Process :=
  {env := {frame with gas := 32002 + budget}
   journal := j
   cpu := {memory := init, stack := [5, 0, init.length, 77]}
   returnData := [0xa5]}

private def checkNext (p : Process) (word left : Nat) (reply : Bytes) (check : State → Bool) : Bool :=
  match LocalCreate.step p with
  | .next q =>
    q.cpu.pc == 1 && q.cpu.stack == [word, 77] && q.returnData == reply &&
    q.env.gas == left && check q.journal
  | _ => false

private def original (j : State) : Bool :=
  j.ledger.balance parent == 10 && j.ledger.balance child == 3 &&
  j.ledger.state.current child 7 == 99 && j.ledger.state.original child 7 == 99 &&
  j.ledger.state.current child 0 == 0 && !j.warmSlot child 0 && j.ledger.state.logs.isEmpty

private def attempted (j : State) : Bool :=
  original j && j.ledger.nonce parent == 2 && j.warm child

private def failed (j : State) : Bool :=
  attempted j && j.ledger.nonce child == 0 && j.ledger.code child == []

private def installed (j : State) : Bool :=
  j.ledger.nonce parent == 2 && j.ledger.nonce child == 1 && j.warm child &&
  j.ledger.balance parent == 5 && j.ledger.balance child == 8 &&
  j.ledger.state.original child 7 == 0 && j.ledger.state.current child 7 == 0

-- CALLER -> slot 0, LOG0, return CALLVALUE as one byte. Previous ETH at the
-- destination stays there, while the constructor sees the endowment alone.
private def storeAndLog : Bytes := [0x33, 0x5f, 0x55, 0x5f, 0x5f, 0xa0]
private def ok := storeAndLog ++ [0x34, 0x5f, 0x52, 0x60, 1, 0x60, 31, 0xf3]
#guard checkNext (input ok) child.val (64000 - 22104 - 379 - 10 - 6 - 200) [] fun j =>
  installed j && j.ledger.code child == [5] && j.ledger.state.current child 0 == parent.val &&
  j.warmSlot child 0 && j.ledger.state.logs == [⟨child.val, [], []⟩]

-- A reverted child returns its precise bytes and unused gas. Its storage,
-- warming of slot 0 and log are discarded, but the attempted CREATE is visible.
private def reject := storeAndLog ++ [0x60, 0x42, 0x5f, 0x52, 0x60, 1, 0x60, 31, 0xfd]
#guard checkNext (input reject) 0 (64000 - 22104 - 379 - 11 - 6) [0x42] failed

-- One byte of code. At 211 gas EIP-150 reserves 3 gas and forwards
-- exactly 8 for initcode and 200 for deposit. One less cannot commit.
private def one : Bytes := [0x60, 1, 0x5f, 0xf3]
#guard checkNext (input one initial 211) child.val 3 [] fun j =>
  installed j && j.ledger.code child == [0]
#guard checkNext (input one initial 210) 0 3 [] failed
-- The constructor consumed 22,499 gas, leaving only 199 of its 22,698 gas.
-- A failed deposit must discard even completed writes and logs.
#guard checkNext (input ok initial 23058) 0 360 [] failed
#guard checkNext (input [0x60, 0xef, 0x5f, 0x52, 0x60, 1, 0x60, 31, 0xf3]) 0 1000 [] failed
#guard checkNext (input [0x50]) 0 1000 [] failed -- exceptional halt, POP on empty stack
#guard checkNext (input [0]) child.val 64000 [] fun j => installed j && j.ledger.code child == []

-- Collision charges the forwarded gas, increments nonce and warms the address.
#guard checkNext (input one (initial 1 2)) 0 1000 [] fun j =>
  attempted j && j.ledger.nonce child == 2
#guard checkNext (input one (initial 1 0 [0x5b])) 0 1000 [] fun j =>
  attempted j && j.ledger.code child == [0x5b]

-- Pre-entry failures return the forwarded gas and skip warming and nonce changes.
private def refused (nonce : Nat) (j : State) : Bool :=
  original j && !j.warm child && j.ledger.nonce parent == nonce &&
  !(j.warm (EVM.Create.address parent nonce))
#guard checkNext (input one (initial (2^64-1))) 0 64000 [] (refused (2^64-1))
#guard checkNext (input one {initial with depth := 1024}) 0 64000 [] (refused 1)
#guard checkNext (input one {initial with depth := 1023}) child.val (64000 - 208) [] installed
#guard checkNext {(input one) with cpu := ⟨0, [11, 0, 4, 77], one⟩} 0 64000 [] (refused 1)

private def exceptional (p : Process) : Bool :=
  match LocalCreate.step p with
  | .halt .exception 0 => true
  | _ => false
#guard exceptional {(input one) with env := {frame with readOnly := true}}
#guard exceptional {(input one) with env := {frame with gas := 32001}}
#guard exceptional {(input one) with env := {frame with gas := 500000}, cpu := {stack := [0, 0, 49153]}}
#guard exceptional {(input one) with cpu := {stack := [5, 0]}}

-- At the maximum initcode size the zero-filled memory is charged once.
-- 1,536 words cost 9,216 for expansion and 3,072 for the initcode charge.
#guard checkNext {(input one) with cpu := {stack := [5, 0, 49152, 77]}}
  child.val (96002 - 32000 - 9216 - 3072) [] installed
-- A zero-length input at a high offset must not expand memory.
#guard checkNext {(input one) with cpu := {stack := [5, 2^256-1, 0, 77]}}
  child.val (96002 - 32000) [] installed

-- PUSH4 init, MSTORE, CREATE(value=5), followed by STOP or a parent REVERT.
private def run (init tail : Bytes) : Option Outcome :=
  let code := [0x63] ++ init ++ [0x5f, 0x52, 0x60, 4, 0x60, 28, 0x60, 5, 0xf0] ++ tail
  let j := initial
  LocalCreate.run {j with ledger := {j.ledger with code := fun a => if a == parent then code else []}} frame

#guard match run one [0] with
  | some a => a.exit == .returned [] && installed a.pending
  | none => false
#guard match run one [0x5f, 0x5f, 0xfd] with
  | some a => a.exit == .reverted [] && refused 1 a.pending && a.pending.ledger.code child == []
  | none => false
-- A nested CREATE in the constructor cannot be treated as an ordinary failed creation.
#guard (run [0x5f, 0x5f, 0x5f, 0xf0] [0]).isNone

end TestLocalCreate
