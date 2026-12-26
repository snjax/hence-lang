import Hence.World.Pure
import Hence.World.Layout

/- One Cancun CALL, STATICCALL or DELEGATECALL instruction on an already
   entered runtime frame. Transactions supply initial balances, warm sets
   and depth. The nested evaluator is a parameter, not a default success. -/
namespace Hence.World.Calls

/-- S carries the remainder of the reversible state, including storage,
    logs, transient storage, refunds and account lifecycle data. -/
structure Ledger (S : Type) where
  state : S
  balance : Address → Nat := fun _ => 0
  nonce : Address → Nat := fun _ => 0
  code : Address → Bytes := fun _ => []

structure Journal (S : Type) where
  ledger : Ledger S
  warm : Address → Bool := fun _ => false
  /-- Same word representation as EVM.Storage.State.warm. -/
  warmSlot : Address → Nat → Bool := fun _ _ => false
  depth : Nat := 0

/-- env.gas is the parent's remaining gas at this instruction, and is
    updated when the child finishes. Stack head is the top. -/
structure Running (S O : Type) where
  env : Frame
  cpu : EVM.Frame
  journal : Journal S
  returnData : Bytes := []
  observations : List O := []

structure Message where
  kind : Kind
  target : Address
  requested : Nat
  inOffset : Nat
  inSize : Nat
  outOffset : Nat
  outSize : Nat
  rest : List Nat
  deriving DecidableEq, Repr

inductive Parsed where
  | unsupported
  | underflow
  | call (msg : Message)
  deriving DecidableEq, Repr

def parse (op : UInt8) (stack : List Nat) : Parsed :=
  match op.toNat, stack with
  | 0xf1, g :: a :: v :: i :: n :: o :: m :: rest =>
    .call ⟨.call v, Fin.ofNat _ a, g, i, n, o, m, rest⟩
  | 0xf4, g :: a :: i :: n :: o :: m :: rest =>
    .call ⟨.delegateCall, Fin.ofNat _ a, g, i, n, o, m, rest⟩
  | 0xfa, g :: a :: i :: n :: o :: m :: rest =>
    .call ⟨.staticCall, Fin.ofNat _ a, g, i, n, o, m, rest⟩
  | 0xf1, _ | 0xf4, _ | 0xfa, _ => .underflow
  | _, _ => .unsupported

/-- A delegate inherits callvalue but neither pays ETH nor receives the
    value-transfer stipend. -/
def Message.transfer (m : Message) : Nat :=
  match m.kind with | .call n => n | _ => 0

def endOf (off size : Nat) : Nat := if size = 0 then 0 else off + size

def Message.memorySize (m : Message) (memory : Bytes) : Nat :=
  32 * EVM.words (max memory.length (max (endOf m.inOffset m.inSize) (endOf m.outOffset m.outSize)))

variable {S O : Type}

def Ledger.alive (l : Ledger S) (a : Address) : Bool :=
  l.balance a != 0 || l.nonce a != 0 || !(l.code a).isEmpty

def Ledger.transfer (l : Ledger S) (src dst : Address) (value : Nat) : Ledger S :=
  if value = 0 ∨ src = dst then l else
    { l with balance := fun a =>
        if a = src then l.balance src - value
        else if a = dst then l.balance dst + value
        else l.balance a }

def Journal.touch (j : Journal S) (a : Address) : Journal S :=
  {j with warm := fun b => b == a || j.warm b}

def overhead (p : Running S O) (m : Message) : Nat :=
  let memory := EVM.memCost (m.memorySize p.cpu.memory) - EVM.memCost p.cpu.memory.length
  let access := if p.journal.warm m.target then 100 else 2600
  let payment := if m.transfer = 0 then 0 else
    9000 + (if p.journal.ledger.alive m.target then 0 else 25000)
  memory + access + payment

/-- EIP-150 applies after all other charges. The stipend is added to the
    child's budget and is not charged a second time. -/
def forwarded (after requested : Nat) : Nat := min requested (after - after / 64)

def stipend (m : Message) : Nat := if m.transfer = 0 then 0 else 2300

structure Ticket (S O : Type) where
  suspended : Running S O
  msg : Message
  child : Frame

def Ticket.entry (t : Ticket S O) : Journal S :=
  let j := t.suspended.journal
  { j with ledger := j.ledger.transfer t.suspended.env.owner t.msg.target t.msg.transfer,
           depth := j.depth + 1 }

def data : Exit → Bytes
  | .returned bs | .reverted bs => bs
  | _ => []

/-- Refund and retain return data even on REVERT. Only a successful
    execution commits the ETH transfer and the child journal. -/
def finishCall (t : Ticket S O) (a : Attempt (Journal S) O) : Running S O :=
  let p := t.suspended
  let bs := data a.exit
  let partialData := bs.take t.msg.outSize
  let cpu := {p.cpu with
    memory := EVM.put p.cpu.memory t.msg.outOffset partialData
    stack := (if a.exit.success then 1 else 0) :: p.cpu.stack}
  let settled := a.finish p.journal
  { env := {p.env with gas := p.env.gas + a.gasLeft}
    cpu, journal := {settled with depth := p.journal.depth}
    returnData := bs, observations := p.observations ++ a.observed }

inductive Begin (S O : Type) where
  | unsupported
  | exception
  | refused (parent : Running S O)
  | entered (ticket : Ticket S O)
  /-- The machine itself answers. Nobody else runs. -/
  | answered (ticket : Ticket S O) (answer : Attempt (Journal S) O)

def invoke (p : Running S O) (m : Message) : Begin S O :=
  let fixed := overhead p m
  if p.env.gas < fixed then .exception else
  let budget := p.env.gas - fixed
  let reserve := forwarded budget m.requested
  let gas := reserve + stipend m
  let memory := EVM.slice p.cpu.memory 0 (m.memorySize p.cpu.memory)
  let args := EVM.slice memory m.inOffset m.inSize
  match p.env.child m.kind m.target args gas with
  | none => .exception
  | some child =>
    let paused := {p with
      cpu := ⟨p.cpu.pc + 1, m.rest, memory⟩
      env := {p.env with gas := budget - reserve}
      journal := p.journal.touch m.target
      returnData := []}
    let t : Ticket S O := ⟨paused, m, child⟩
    if p.journal.depth + 1 > 1024 ∨ p.journal.ledger.balance p.env.owner < m.transfer then
      .refused (finishCall t ⟨paused.journal, .refused, gas, []⟩)
    else .entered t

/-- What the calling frame decides. Whoever is called has not run yet. Runtime
    lookup is by code address, which can differ from the owner. -/
def dial (p : Running S O) : Begin S O :=
  let code := p.journal.ledger.code p.env.codeAt
  match parse (code[p.cpu.pc]?.getD 0) p.cpu.stack with
  | .unsupported => .unsupported
  | .underflow => .exception
  | .call msg => invoke p msg

/-- The contracts that the machine itself contains, as far as they are modelled:
    the price of a call and its answer. Address 4 copies its input. -/
def builtin (a : Address) (input : Bytes) : Option (Nat × Bytes) :=
  if a.val = 4 then some (15 + 3 * EVM.words input.length,input) else none

/-- Such a contract runs no code, calls nobody and changes nothing. With less gas
    than its price the call fails and all its gas is gone. A call that sends ether
    is not answered here, because a payment has to be visible as a call of another
    contract, and neither is a DELEGATECALL. Both have no result in this model. -/
def Ticket.builtin (t : Ticket S O) : Option (Attempt (Journal S) O) :=
  if t.msg.kind = .call 0 ∨ t.msg.kind = .staticCall then
    (Calls.builtin t.child.codeAt t.child.data).map fun (price,answer) =>
      if t.child.gas < price then ⟨t.suspended.journal,.exception,0,[]⟩
      else ⟨t.suspended.journal,.returned answer,t.child.gas - price,[]⟩
  else none

def beginCall (p : Running S O) : Begin S O :=
  match dial p with
  | .entered t => match t.builtin with
    | some a => .answered t a
    | none => .entered t
  | b => b

inductive Result (S O : Type) where
  | exception
  | next (parent : Running S O)

/-- An exception of the caller aborts its enclosing frame. A refusal or a
    child exception resumes that caller with a zero success bit. -/
def Step (body : Bytes → Rule (Journal S) O) (p : Running S O) (out : Result S O) : Prop :=
  match beginCall p with
  | .unsupported => False
  | .exception => out = .exception
  | .refused q => out = .next q
  | .answered t a => out = .next (finishCall t a)
  | .entered t => ∃ a, (Machine.mk (fun j => j.ledger.code) body).step t.entry t.child a ∧
      out = .next (finishCall t a)

abbrev Interpreter (S O : Type) := Bytes → Journal S → Frame → Option (Attempt (Journal S) O)

def execute (body : Interpreter S O) (p : Running S O) : Option (Result S O) :=
  match beginCall p with
  | .unsupported => none
  | .exception => some .exception
  | .refused q => some (.next q)
  | .answered t a => some (.next (finishCall t a))
  | .entered t => do
    let a ← body (t.entry.ledger.code t.child.codeAt) t.entry t.child
    return .next (finishCall t a)

/-- These have no code. `beginCall` answers the calls that it models, and the others
    have no result. -/
def precompile (a : Address) : Bool := 1 ≤ a.val && a.val ≤ 10

def pureBody : Interpreter S O := fun code j f =>
  if precompile f.codeAt then none else
    Pure.observed j (EVM.run code (Pure.input f) f.gas)

theorem executable (body : Interpreter S O) (p : Running S O) (out : Result S O) :
    execute body p = some out ↔
    Step (fun code j f a => body code j f = some a) p out := by
  cases h : beginCall p <;> simp [execute, Step, h, Machine.step, eq_comm]
  case entered t =>
    cases body (t.entry.ledger.code t.child.codeAt) t.entry t.child <;> simp [eq_comm]

end Hence.World.Calls
