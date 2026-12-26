import Hence.World.CallProof
import Hence.EVM.Storage

/- Cancun runtime frames with an actual shared journal. Storage.step
   handles all ordinary local instructions. Only unsupported instructions
   reach the additional cases below. Creation, precompiles and other
   unsupported cases yield none even inside a nested call. -/
namespace Hence.World.Execution
open Calls

structure Accounts where
  /-- Chosen at block entry and read-only throughout the call tree. -/
  timestamp : Fin EVM.modulus := 0
  original : Address → Nat → Nat := fun _ _ => 0
  current : Address → Nat → Nat := fun _ _ => 0
  transient : Address → Nat → Nat := fun _ _ => 0
  logs : List EVM.Storage.Log := []
  refund : Int := 0

/-- Entered calls in preorder. A parent revert does not erase what other
    frames could observe, including any successful nested views. -/
structure Observation where
  kind : Kind
  frame : Frame
  exit : Exit
  gasLeft : Nat
  deriving DecidableEq, Repr

abbrev State := Journal Accounts
abbrev Process := Running Accounts Observation
abbrev Outcome := Attempt State Observation
abbrev Call := Ticket Accounts Observation

def project (j : State) (self : Address) : EVM.Storage.State :=
  {current := j.ledger.state.current self, warm := j.warmSlot self,
   refund := j.ledger.state.refund, logs := j.ledger.state.logs}

def patch (j : State) (self : Address) (s : EVM.Storage.State) : State :=
  let a := j.ledger.state
  let next := {a with
    current := fun addr => if addr = self then s.current else a.current addr
    refund := s.refund
    logs := s.logs}
  {j with ledger := {j.ledger with state := next}
          warmSlot := fun addr => if addr = self then s.warm else j.warmSlot addr}

def context (j : State) (f : Frame) : EVM.Storage.Env :=
  {original := j.ledger.state.original f.owner, self := f.owner.val,
   static := f.readOnly, caller := f.sender.val}

def image (p : Process) := p.journal.ledger.code p.env.codeAt

inductive Action where
  | next (q : Process)
  | enter (t : Call)
  | halt (exit : Exit) (left : Nat)
  | unsupported

def advance (p : Process) (cost guard : Nat) (cpu : EVM.Frame) (j : State) : Action :=
  if p.env.gas < cost ∨ p.env.gas < guard ∨ cpu.stack.length > 1024 then .halt .exception 0
  else .next {p with cpu, journal := j, env := {p.env with gas := p.env.gas - cost}}

def writeTransient (j : State) (owner : Address) (key value : Nat) : State :=
  let before := j.ledger.state
  let after := {before with transient := fun a k =>
    if a = owner ∧ k = key then value else before.transient a k}
  {j with ledger := {j.ledger with state := after}}

/-- EIP-5656 reads the original bytes, including when the ranges overlap.
    Charge both ranges before allocating. An empty range expands neither. -/
def copy (p : Process) (source : Bytes) (dst src size : Nat) (rest : List Nat) (mcopy := false) : Action :=
  let cost := 3 + 3*EVM.words size + EVM.expand p.cpu.memory (cond mcopy (max dst src) dst) size
  if p.env.gas < cost then .halt .exception 0 else
  let memory := if mcopy then EVM.Storage.extend p.cpu.memory src size else p.cpu.memory
  advance p cost 0 ⟨p.cpu.pc+1, rest, EVM.put memory dst (EVM.slice source src size)⟩ p.journal

def extra (p : Process) : Action :=
  let j := p.journal
  let next := fun fee stack state =>
    advance p fee 0 ⟨p.cpu.pc+1,stack,p.cpu.memory⟩ state
  let remote := fun a stack result =>
    next (if j.warm a then 100 else 2600) (result :: stack) (j.touch a)
  match ((image p)[p.cpu.pc]?.getD 0).toNat, p.cpu.stack with
  | 0x30, stack => next 2 (p.env.owner.val :: stack) j
  | 0x31, x::rest =>
    let a := Fin.ofNat _ x
    remote a rest (j.ledger.balance a)
  | 0x37, dst::off::size::rest => copy p p.env.data dst off size rest
  | 0x3b, x::rest =>
    let a := Fin.ofNat _ x
    remote a rest (j.ledger.code a).length
  | 0x3d, stack => next 2 (p.returnData.length :: stack) j
  | 0x3e, dst::off::size::rest =>
    if off + size > p.returnData.length then .halt .exception 0
    else copy p p.returnData dst off size rest
  | 0x42, stack => next 2 (j.ledger.state.timestamp.val :: stack) j
  | 0x47, stack => next 5 (j.ledger.balance p.env.owner :: stack) j
  | 0x5a, stack => next 2 ((p.env.gas-2) :: stack) j
  | 0x5c, k::rest => next 100 (j.ledger.state.transient p.env.owner k :: rest) j
  | 0x5d, k::v::rest =>
    if p.env.readOnly then .halt .exception 0
    else next 100 rest (writeTransient j p.env.owner k v)
  | 0x5e, dst::src::size::rest => copy p p.cpu.memory dst src size rest true
  | 0x31, _ | 0x37, _ | 0x3b, _ | 0x3e, _ | 0x5c, _ | 0x5d, _ | 0x5e, _ => .halt .exception 0
  | _, _ =>
    match beginCall p with
    | .exception => .halt .exception 0
    | .refused q => .next q
    | .answered t a => .next (finishCall t a)
    | .entered t => .enter t
    | .unsupported => .unsupported

def step [H : EVM.Hash] (p : Process) : Action :=
  match EVM.Storage.step (image p) (Pure.input p.env) (context p.journal p.env)
      p.cpu (project p.journal p.env.owner) with
  | .next cost guard b s => advance p cost guard b (patch p.journal p.env.owner s)
  | .halt cost reverted data =>
    if p.env.gas < cost then .halt .exception 0
    else .halt (if reverted then .reverted data else .returned data) (p.env.gas-cost)
  | .exception => .halt .exception 0
  | .unsupported => extra p

def start (j : State) (f : Frame) : Process := {env := f, cpu := {}, journal := j}

def resume (t : Call) (a : Outcome) : Process :=
  let observed := ⟨t.msg.kind,t.child,a.exit,a.gasLeft⟩ :: a.observed
  finishCall t {a with observed}

def close (entry : State) (p : Process) (exit : Exit) (left : Nat) : Outcome :=
  ⟨if exit.success then p.journal else entry,exit,left,p.observations⟩

/-- Fuel bounds the length of a branch in the execution tree. The actual
    gas left in each suspended frame is always taken from the machine. -/
def drive [H : EVM.Hash] (entry : State) : Nat → Process → Option Outcome
  | 0, _ => none
  | fuel+1, p =>
    match step p with
    | .next q => drive entry fuel q
    | .enter t =>
      if precompile t.child.codeAt then none else do
        let a ← drive t.entry fuel (start t.entry t.child)
        drive entry fuel (resume t a)
    | .halt e left => some (close entry p e left)
    | .unsupported => none

def run [H : EVM.Hash] (j : State) (f : Frame) : Option Outcome :=
  if precompile f.codeAt then none else drive j (f.gas+1) (start j f)

def machine [H : EVM.Hash] : Machine State Observation where
  code j := j.ledger.code
  run bytes j f a := j.ledger.code f.codeAt = bytes ∧ run j f = some a

end Hence.World.Execution
