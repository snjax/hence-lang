import Hence.World.ExecutionPath
import Hence.EVM.CreateAddress
import Hence.EVM.Deployment

/-!
Cancun CREATE in a parent runtime. Local constructors use the full
Storage interpreter on initcode. Child calls use the ordinary World
interpreter. A nested CREATE or a nonlocal constructor remains unsupported.
Refs: ethereum/execution-specs, forks/cancun/vm/instructions/system.py
(generic_create, create) and vm/interpreter.py (process_create_message).
-/
namespace Hence.World.Execution.LocalCreate
open Calls

/-- Warm the destination even on collision or constructor failure.
The increment is reverted only if the parent frame reverts. -/
def attempt (j : State) (owner addr : Address) : State :=
  let l := j.ledger
  let next := {l with nonce := fun a => if a = owner then l.nonce a + 1 else l.nonce a}
  {j.touch addr with ledger := next}

/-- Reset the new account's storage, retain its previous ETH balance,
and install the code only after the full code-deposit charge. -/
def install (j : State) (owner addr : Address) (value : Nat) (code : Bytes)
    (post : EVM.Storage.State) : State :=
  let l := j.ledger.transfer owner addr value
  let a := l.state
  let fresh := {a with
    original := fun b => if b = addr then fun _ => 0 else a.original b
    current := fun b => if b = addr then post.current else a.current b
    logs := post.logs
    refund := post.refund}
  let next := {l with
    state := fresh
    nonce := fun b => if b = addr then 1 else l.nonce b
    code := fun b => if b = addr then code else l.code b}
  {j with ledger := next, warmSlot := fun b => if b = addr then post.warm else j.warmSlot b}

def pushResult (p : Process) (j : State) (word left : Nat) (data : Bytes) : Action :=
  .next {p with cpu := {p.cpu with stack := word :: p.cpu.stack}
                env := {p.env with gas := p.env.gas + left}
                journal := j
                returnData := data}

/-- No intrinsic transaction fee or end-of-transaction refund here. -/
def finish (p : Process) (j : State) (addr : Address) (value : Nat) :
    EVM.Storage.Outcome → Action
  | (.done false code left,post) =>
    if EVM.Deployment.validCode code ∧ EVM.Deployment.deposit code ≤ left then
      let next := install j p.env.owner addr value code post
      pushResult p next addr.val (left - EVM.Deployment.deposit code) []
    else pushResult p j 0 0 []
  | (.done true data left,_) => pushResult p j 0 left data
  | (.exception,_) => pushResult p j 0 0 []
  | (.unsupported,_) => .unsupported

def cost (memory : Bytes) (off size : Nat) :=
  32000 + EVM.expand memory off size + 2 * EVM.words size

def create [H : EVM.Hash] (p : Process) (value off size : Nat) (rest : List Nat) : Action :=
  let fee := cost p.cpu.memory off size
  if p.env.readOnly ∨ size > 49152 ∨ p.env.gas < fee then .halt .exception 0 else
  let budget := p.env.gas - fee
  let child := budget - budget / 64
  let owner := p.env.owner
  let j := p.journal
  let n := j.ledger.nonce owner
  let paused := {p with
    cpu := ⟨p.cpu.pc + 1,rest,EVM.Storage.extend p.cpu.memory off size⟩
    env := {p.env with gas := budget - child}}
  if j.depth + 1 > 1024 ∨ j.ledger.balance owner < value ∨ n ≥ 2^64 - 1 then
    pushResult paused j 0 child []
  else
    let addr := EVM.Create.address owner n
    let active := attempt j owner addr
    if j.ledger.nonce addr ≠ 0 ∨ j.ledger.code addr ≠ [] then pushResult paused active 0 0 [] else
    let init := EVM.slice p.cpu.memory off size
    let state : EVM.Storage.State :=
      {warm := j.warmSlot addr, logs := j.ledger.state.logs, refund := j.ledger.state.refund}
    finish paused active addr value (EVM.Storage.run init ⟨[],value⟩
      {caller := owner.val, self := addr.val} child state)

def step [H : EVM.Hash] (p : Process) : Action :=
  if (image p)[p.cpu.pc]?.getD 0 = 0xf0 then
    match p.cpu.stack with
    | value :: off :: size :: rest => create p value off size rest
    | _ => .halt .exception 0
  else Execution.step p

def drive [H : EVM.Hash] (entry : State) : Nat → Process → Option Outcome
  | 0, _ => none
  | fuel+1, p =>
    match step p with
    | .next q => drive entry fuel q
    | .enter t => do
      let child ← Execution.run t.entry t.child
      drive entry fuel (resume t child)
    | .halt e left => some (close entry p e left)
    | .unsupported => none

def run [H : EVM.Hash] (j : State) (f : Frame) : Option Outcome :=
  if precompile f.codeAt then none else drive j (f.gas+1) (start j f)

end Hence.World.Execution.LocalCreate
