import FormalEVM.IR.Auto.Access
import FormalEVM.IR.Auto.Batch.History
import FormalEVM.IR.Auto.Batch.PairScope

/-! Independent check of finite Cancun traces for local constructors and
zero-value top-level calls. Addresses are supplied by the environment. Assume
valid envelopes, supplied access lists and timestamps and a coinbase outside
the project. No sender nonce or ETH settlement is modelled. -/
namespace FormalEVM.IR.Auto.Batch.ProjectReplay
open World World.Execution

structure Child where
  kind : Kind
  sender : Address
  target : Address
  input : Bytes
  result : Exit
  deriving DecidableEq

def child (o : Observation) : Child :=
  ⟨o.kind, o.frame.sender, o.frame.codeAt, o.frame.data, o.exit⟩

structure Transaction where
  deploy : Option Nat
  sender : Address
  target : Address
  input : Bytes
  limit : Nat
  used : Nat
  now : Fin EVM.modulus
  result : Exit
  logs : List EVM.Storage.Log
  children : List Child
  access : EVM.Deployment.AccessList := []
  /-- Optional opening ETH balances. Only the first envelope seeds the ledger.
      No transaction can reset a balance during replay. -/
  initialFunds : List (Address × Nat) := []

def openingLedger (txs : List Transaction) : State :=
  let funds := txs.head?.map (·.initialFunds) |>.getD []
  -- Local constructors cannot inspect accounts or call peers. Their
  -- settlement is computed from the actual receipts by ProjectInputs.
  -- A creator remains live even when its last fee consumed its full balance.
  {ledger := {state := {}, balance := fun x => (funds.lookup x).getD 0
              nonce := fun x => if funds.isEmpty then 0 else
                if txs.any (fun t => t.deploy.isSome && t.sender == x) then 1 else 0}}

def withFunds (balances : List (Address × Nat)) : List Transaction → List Transaction
  | [] => []
  | t :: ts => {t with initialFunds := balances} :: ts

def setup (t : Transaction) : Invocation :=
  Access.call t.sender t.target 0 t.input t.limit t.now t.access

abbrev Images := List (Bytes × Bytes)

/-- The DSL constructor must choose the declared peers in role order. -/
def binds {σ : Type} (ctor : DSL.Fixed.Constructor σ) (targets : σ → List Nat)
    (roles : List (Nat × Address)) (txs : List Transaction) : Bool := Id.run do
  let mut deployed := []
  for t in txs do
    if t.deploy == some 0 then
      let args := decode (ctor.inputs.flatMap DSL.Fixed.Field.layout).length t.input
      let .done s := ctor.init ⟨t.sender.val,t.target.val,t.now.val⟩ args | return false
      return targets s == roles.map (·.2.val) && roles.all deployed.contains
    else if let some i := t.deploy then
      deployed := (i,t.target) :: deployed
  return false

def deployments (txs : List Transaction) (index : Nat) : List Address :=
  (txs.filter (·.deploy == some index)).map (·.target)

/-- Project requests from the same trace used to check the receipts.
    Include entered calls even when their parent rolled back. -/
def requestsFor (txs : List Transaction) (addresses : List Address) : List PairScope.Request :=
  txs.flatMap fun t =>
    (if t.deploy.isNone && addresses.contains t.target then
      [⟨t.sender, 0, t.input⟩] else []) ++
    t.children.filterMap fun c =>
      if addresses.contains c.target then
        some ⟨c.sender, match c.kind with | .call n => n | _ => 0, c.input⟩
      else none

def requests (txs : List Transaction) (index : Nat) : List PairScope.Request :=
  requestsFor txs (deployments txs index)

/-- An annotating executor must erase to the unmodified World machine,
    including when execution is unsupported. -/
structure Runner (α : Type) where
  invoke : State → World.Frame → Option (Outcome × α)
  erase : ∀ j f, (invoke j f).map Prod.fst = World.Execution.run j f

def checkUsing {α : Type} (runner : Runner α)
    (images : Images) (j : State) (t : Transaction) : Except String (State × Option α) := do
  if !Access.valid t.access || Calls.precompile t.target || j.ledger.code t.sender != [] then
    throw "invalid account"
  if let some i := t.deploy then
    let some (boot, image) := images[i]? | throw "missing image"
    if j.ledger.nonce t.target != 0 || j.ledger.code t.target != [] || t.target == t.sender then
      throw "occupied address"
    let .created code post gas := Creation.run (boot ++ t.input)
        ⟨t.now, t.sender, t.target, 0, t.limit, t.access⟩ | throw "creation failed"
    if code != image || t.result != .returned code then throw "runtime differs"
    if gas != t.used then throw s!"creation used {gas} gas"
    if post.logs != t.logs || !t.children.isEmpty then throw "creation effects differ"
    return (Creation.activate t.target code post j.ledger {},none)
  if j.ledger.code t.target == [] then throw "no runtime"
  if t.limit < Access.intrinsic t.input + EVM.Deployment.accessFee t.access then
    throw "intrinsic gas"
  let some (a,trace) := runner.invoke ((setup t).enter j) (setup t).frame
    | throw "unsupported execution"
  if a.exit != t.result then throw "exit differs"
  if a.observed.map child != t.children then throw "call trace differs"
  let post := a.pending.ledger.state
  if post.logs != t.logs then throw "logs differ"
  let gross := t.limit - a.gasLeft
  let gas := gross - EVM.Storage.cappedRefund gross post.refund
  if gas != t.used then throw s!"call used {gas} gas"
  return (a.pending,some trace)

def ordinary : Runner Unit where
  invoke j f := (World.Execution.run j f).map fun o => (o,())
  erase j f := by cases World.Execution.run j f <;> rfl

def checkTx (images : Images) (j : State) (t : Transaction) : Except String State :=
  (checkUsing ordinary images j t).map Prod.fst

def firstFailure (images : Images) (txs : List Transaction) : Option (Nat × String) := Id.run do
  let mut j := openingLedger txs
  let mut index := 0
  for t in txs do
    index := index + 1
    match checkTx images j t with
    | .error msg => return some (index, msg)
    | .ok next => j := next
  return none

end FormalEVM.IR.Auto.Batch.ProjectReplay
