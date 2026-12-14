import FormalEVM.DSL.Service.Route

/- A gas-independent relation on observable accounts. A registered service
   executes its own DSL. For an unregistered endpoint the imported relation
   must supply the behavior of the actual external execution, including
   whatever dependency evidence the request requires. -/
namespace FormalEVM.DSL.Service

structure World where
  balance : Nat → Nat
  state : Nat → State

namespace World

/-- The transferred amount is visible at entry to the child. -/
def pay (w : World) (caller : Nat) (i : Invocation) : World :=
  {w with balance := fun addr =>
    if caller = i.target then w.balance addr
    else if addr = i.target then w.balance addr + i.amount
    else if addr = caller then w.balance addr - i.amount
    else w.balance addr}

theorem received (w : World) {caller : Nat} {i : Invocation} (different : caller ≠ i.target) :
    (w.pay caller i).balance i.target = w.balance i.target + i.amount := by
  simp [pay,different]

theorem spent (w : World) {caller : Nat} {i : Invocation} (different : caller ≠ i.target) :
    (w.pay caller i).balance caller = w.balance caller - i.amount := by
  simp [pay,different]

theorem zero (w : World) (caller : Nat) {i : Invocation} (h : i.amount = 0) :
    w.pay caller i = w := by
  simp [pay,h]

def install (w : World) (addr : Nat) (t : State) : World :=
  {w with state := fun k => if k = addr then t else w.state k}

def settle (before after : World) (owner : Nat) (t : State) : Return → World
  | .success _ => after.install owner t
  | .failure _ => before

end World

structure Origin where
  caller : Nat
  timestamp : Nat
  static : Bool := false
  locked : List Nat := []
  deriving Repr, DecidableEq

def Origin.child (o : Origin) (i : Invocation) : Origin :=
  {o with caller := i.target, locked := i.target :: o.locked, static := i.static o.static}

def Origin.allowed (o : Origin) (w : World) (i : Invocation) : Prop :=
  i.target ∉ o.locked ∧ i.amount ≤ w.balance o.caller ∧ (o.static = true → i.amount = 0)

def Origin.ambient (o : Origin) (w : World) (i : Invocation) : Ambient :=
  {self := i.target, value := i.amount, timestamp := o.timestamp,
   balance := (w.pay o.caller i).balance i.target}

def Invocation.args : Invocation → List Nat
  | .send .. => []
  | .abi _ _ _ xs .. => xs

def Origin.context (o : Origin) (w : World) (i : Invocation) : Context :=
  {read := w.state i.target,sender := o.caller,static := i.static o.static,args := i.args}

/-- Child prices observe that child's current balance, including payment.
    The lock on the caller does not shadow the balance of a different pool. -/
theorem Origin.live (o : Origin) (w : World) {i : Invocation} (different : o.caller ≠ i.target) :
    (o.ambient w i).balance - (o.ambient w i).value = w.balance i.target ∧
      (o.context w i).read = w.state i.target := by
  simp [ambient,context,World.received w different]

def Invocation.select (i : Invocation) (p : Program) : Target :=
  match i with
  | .send .. => .empty
  | .abi _ _ sig .. =>
    if p.canonical.contains sig.canonical then .named sig.name else .invalid

def Invocation.refused : Invocation → Answer
  | .send .. => .send false []
  | .abi .. => .abi .reverted

def Invocation.matches : Invocation → Answer → Prop
  | .send ..,.send .. | .abi ..,.abi .. => True
  | _,_ => False

def Answer.failed : Answer → Bool
  | .send ok _ => !ok
  | .abi .reverted => true
  | .abi _ => false

/-- Statically typed calls consume an ABI word, including a zero boolean.
    The native send protocol uses only the success flag. -/
def Invocation.observe (i : Invocation) : Return → Answer
  | .failure _ => i.refused
  | .success xs => match i with
    | .send .. => .send true []
    | .abi _ _ sig .. =>
      if sig.output == .unit then .abi (.returned 0)
      else match xs with
        | [] => .abi .malformed
        | n :: _ => if sig.output.fits n then .abi (.returned n) else .abi .malformed

structure Network where
  code : Nat → Option Program
  /-- The world passed here already includes the native payment. A failure
      rolls it back. Only the public accounts outside locked frames are mutable. -/
  foreign : Origin → Invocation → World → Answer → World → Prop

namespace Network
variable (net : Network)

mutual

/-- An edge is one attempted call. An active ancestor is inaccessible for
    both reads and writes. Other services start in the latest committed world. -/
inductive Edge : Origin → World → Invocation → Answer → World → Prop
  | refused {o w i} (denied : ¬ o.allowed w i) : Edge o w i i.refused w
  | external {o w i r w'} (allowed : o.allowed w i) (unknown : net.code i.target = none)
      (shape : i.matches r) (run : net.foreign o i (w.pay o.caller i) r w')
      (rollback : r.failed = true → w' = w)
      (readonly : i.static o.static = true → w' = w)
      (isolated : ∀ addr ∈ o.locked, w'.state addr = w.state addr) :
      Edge o w i r w'
  | localService {o w i p rs out t after} (allowed : o.allowed w i)
      (linked : net.code i.target = some p)
      (run : p.admits (i.select p) (o.ambient w i) (o.context w i) rs out t)
      (nested : Trace (o.child i) (w.pay o.caller i) out.trace after)
      (readonly : i.static o.static = true → World.settle w after i.target t out.result = w) :
      Edge o w i (i.observe out.result) (World.settle w after i.target t out.result)

inductive Trace : Origin → World → List Effect → World → Prop
  | done {o w} : Trace o w [] w
  | log {o w name args tail final} (next : Trace o w tail final) :
      Trace o w (.log name args :: tail) final
  | call {o w i r mid tail final} (step : Edge o w i r mid) (next : Trace o mid tail final) :
      Trace o w (.call i r :: tail) final

end

end Network
end FormalEVM.DSL.Service
