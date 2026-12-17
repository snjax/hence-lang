import FormalEVM.DSL.AtomicFactory
import FormalEVM.IR.Auto.CreateBoot
import FormalEVM.World.LocalCreate
import FormalEVM.IR.Auto.ServiceJournal

/-! Concrete histories for dynamically installed exchanges. All CALL frames run
    the account's actual code. The expected response, gas and setup observations
    are supplied independently. A failed step is never a missing observation. -/
namespace FormalEVM.IR.Auto.AtomicFactory
open DSL.AtomicFactory World World.Execution

def Deployment (boot code : Bytes) := ∀ sender addr value gas access,
  EVM.Deployment.run boot sender addr value gas access =
    CreateBoot.receipt boot code addr value gas access

def Installation (boot code : Bytes) := ∀ (p : Process) (off : Nat) (rest : List Nat),
  CreateBoot.Ready p → (image p)[p.cpu.pc]?.getD 0 = 0xf0 →
  p.cpu.stack = 0 :: off :: boot.length :: rest →
  EVM.slice p.cpu.memory off boot.length = boot →
  LocalCreate.step p = CreateBoot.result p off rest boot code

theorem install {boot code : Bytes}
    (h : Proof.Inventory.Boot.checked CreateBoot.emptyPlan CreateBoot.noSlot boot code = true) :
    Installation boot code := fun _ _ _ => CreateBoot.step h

structure Setup where
  gas : Nat
  used : Nat
  success : Bool

structure Row where
  sender : Address
  value : Nat
  data : Bytes
  gas : Nat
  used : Nat
  success : Bool
  reply : Bytes
  setup : Option Setup

structure Network where
  cfg : Config
  factory : Address
  code : Bytes
  child : Bytes
  tokenSlot : Nat
  factorySlot : Nat

structure Snapshot where
  state : State
  book : Registry := initial
  pools : List (Nat × Address) := []

def seed (net : Network) (sender : Address) : Snapshot :=
  {state := {ledger := {
    state := {}
    balance := fun a => if a == sender then 10^24 else 0
    nonce := fun a => if a == net.factory || a == sender then 1 else 0
    code := fun a => if a == net.factory then net.code else []}}}

def request (reg : Address) (r : Row) : ServiceReplay.Request :=
  {frame := ⟨reg,reg,r.sender,r.value,r.data,r.gas - ServiceReplay.Request.intrinsic r.data,false⟩
   fee := some 0
   opening := some {warm := fun a => a == reg || a == r.sender || Calls.precompile a || a == 0}}

/-- Inspect every pool created so far and every registry key in the history,
    including keys used only by unsuccessful transactions. -/
def agrees (net : Network) (keys : List Nat) (s : Snapshot) : Bool :=
  let l := s.state.ledger
  let f := net.factory
  l.code f == net.code && l.nonce f == s.pools.length + 1 && l.balance f == 0 &&
  l.state.logs.isEmpty && l.state.refund == 0 &&
  keys.all (fun t => l.state.current f t == s.book t) &&
  s.pools.all (fun (t,a) =>
    s.book t == a.val && l.code a == net.child && l.nonce a == 1 && l.balance a == 0 &&
    l.state.current a net.tokenSlot == t && l.state.current a net.factorySlot == f.val)

def observe (net : Network) (addr : Address) (r : Row) (obs : List Observation) :
    Option (List Effect) := do
  match r.setup, obs with
  | none, [] => return []
  | some c, [x] =>
    guard (x.kind == .call 0 && x.frame == ⟨addr,addr,net.factory,0,x.frame.data,c.gas,false⟩)
    guard (x.exit.success == c.success && c.gas == c.used + x.gasLeft)
    let some (.create t) := decode net.cfg r.data r.value | none
    guard (x.frame.data == setupData net.cfg t)
    return [.deployed addr.val, .call addr.val 0 x.frame.data
      (if c.success then some (Calls.data x.exit) else none)]
  | _, _ => none

def vacant (j : State) (a : Address) :=
  j.ledger.nonce a == 0 && (j.ledger.code a).isEmpty && j.ledger.balance a == 0

def advance (net : Network) (keys : List Nat) (s : Snapshot) (r : Row) :
    Option Snapshot := do
  let f := net.factory
  let i := request f r
  let addr := EVM.Create.address f (s.state.ledger.nonce f)
  guard (i.limit == r.gas && decide (i.payable s.state) && vacant s.state addr)
  let o ← LocalCreate.run (i.credit s.state) i.frame
  let j := i.settle s.state o
  guard (o.exit.success == r.success && Calls.data o.exit == r.reply && i.used o j == r.used)
  let effects ← observe net addr r o.observed
  let next ← if r.success then do
      let (book, reply) ← transition net.cfg s.book r.data r.value effects
      guard (r.reply == reply)
      match ← decode net.cfg r.data r.value with
      | .lookup _ =>
        guard (vacant j addr)
        pure {s with state := j, book}
      | .create t => pure {state := j,book,pools := (t,addr)::s.pools}
    else do
      guard (r.reply.isEmpty && vacant j addr)
      -- Rejection by the ABI or an economic guard must precede setup.
      let allowed := (decode net.cfg r.data r.value).bind (plan net.cfg s.book)
      guard (allowed.isSome || effects.isEmpty)
      pure {s with state := j}
  guard (agrees net keys next)
  return next

def checked (net : Network) (sender : Address) (childBoot : Bytes) (rows : List Row) : Bool :=
  valid net.cfg && net.factory == EVM.Create.address sender 0 && net.factory != sender &&
  !net.child.isEmpty && !childBoot.isEmpty &&
  net.code.drop (net.code.length - childBoot.length) == childBoot &&
  net.tokenSlot != net.factorySlot &&
  let keys := rows.map fun r => EVM.read 32 (r.data.drop 4)
  match rows.foldlM (advance net keys) (seed net sender) with
  | none => false
  | some last => !last.pools.isEmpty

end FormalEVM.IR.Auto.AtomicFactory
