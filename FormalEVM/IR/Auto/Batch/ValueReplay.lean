import FormalEVM.IR.Auto.Batch.ProjectReplay

/-! Finite Cancun histories with ETH transfers. The input fixes initial balances,
effective gas prices, timestamps, fresh addresses and valid transaction envelopes.
No access lists, precompiles, external block rewards or outside activity. Only
local constructors are supported. Runtime frames use the shared world machine. -/
namespace FormalEVM.IR.Auto.Batch.ValueReplay
open World World.Execution

abbrev Images := ProjectReplay.Images
abbrev Balances := List (Address × Nat)

/-- Entered calls in preorder, including children of reverted frames.
    A CALL records its ETH amount in the kind. Gas excludes any outer refund. -/
structure Child where
  kind : Kind
  sender : Address
  target : Address
  input : Bytes
  result : Exit
  limit : Nat
  used : Nat
  deriving DecidableEq

def child (o : Observation) : Child :=
  ⟨o.kind, o.frame.sender, o.frame.codeAt, o.frame.data, o.exit,
    o.frame.gas, o.frame.gas - o.gasLeft⟩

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
  value : Nat
  price : Nat
  balances : Balances

private def setBalance (j : State) (who : Address) (amount : Nat) : State :=
  {j with ledger := {j.ledger with
    balance := fun a => if a = who then amount else j.ledger.balance a}}

/-- Restrict constructors to the single-account interpreter. In particular,
    an unsupported constructor observation of a peer cannot be justified by
    silently supplying an empty ledger for that peer. -/
private def create (images : Images) (index : Nat) (j : State) (t : Transaction) :
    Except String State := do
  let some (boot, image) := images[index]? | throw "missing image"
  if j.ledger.nonce t.target != 0 || j.ledger.code t.target != [] then
    throw "occupied address"
  let .created code post gas := EVM.Deployment.run (boot ++ t.input)
      t.sender.val t.target.val t.value t.limit [] | throw "local creation failed"
  if code != image || t.result != .returned code then throw "runtime differs"
  if gas != t.used then throw s!"creation used {gas} gas"
  if post.logs != t.logs || !t.children.isEmpty then throw "creation effects differ"
  return Creation.activate t.target code post j.ledger {}

private def invoke (before paid : State) (t : Transaction) : Except String State := do
  let intrinsic := t.input.foldl (fun n b => n + if b == 0 then 4 else 16) 21000
  if t.limit < intrinsic then throw "intrinsic gas"
  let some a := World.Execution.run paid
      ⟨t.target, t.target, t.sender, t.value, t.input, t.limit - intrinsic, false⟩
    | throw "unsupported execution"
  if a.exit != t.result then throw "exit differs"
  if a.observed.length != t.children.length then throw "child count differs"
  for o in a.observed, c in t.children, i in [:t.children.length] do
    if child o != c then
      throw s!"child {i} differs (forwarded {o.frame.gas}, used {o.frame.gas - o.gasLeft})"
  -- The frame checkpoint already includes msg.value. Roll it back as well
  -- on a root failure, leaving only the prepaid gas outside the checkpoint.
  let post := a.finish before
  if post.ledger.state.logs != t.logs then throw "logs differ"
  let gross := t.limit - a.gasLeft
  let gas := gross - EVM.Storage.cappedRefund gross post.ledger.state.refund
  if gas != t.used then throw s!"call used {gas} gas"
  return post

/-- The supplied effective price buys the gas limit before execution. At
    settlement only used gas is charged. The fee recipient lies outside the
    trace. The nonce field marks account liveness only, including a sender
    spending its full balance, so value CALLs pay the correct account cost. -/
def checkTx (images : Images) (accounts : List Address) (j : State) (t : Transaction) :
    Except String State := do
  if Calls.precompile t.target || Calls.precompile t.sender || j.ledger.code t.sender != [] then
    throw "invalid account"
  if !accounts.contains t.sender || !accounts.contains t.target ||
      !t.children.all (fun c => accounts.contains c.sender && accounts.contains c.target) then
    throw "account outside initial balances"
  if t.limit ≥ 2^64 || t.used > t.limit || t.price ≥ EVM.modulus then throw "invalid gas fields"
  let upfront := t.limit * t.price
  let funds := j.ledger.balance t.sender
  if funds < upfront + t.value then throw "insufficient balance"
  let o : Opening := {
    timestamp := t.now
    warm := fun a => a == t.sender || a == t.target || Calls.precompile a }
  let opened := o.enter (setBalance j t.sender (funds - upfront))
  let before := {opened with ledger := {opened.ledger with
    nonce := fun a => if a = t.sender then 1 else j.ledger.nonce a}}
  let paid := {before with ledger := before.ledger.transfer t.sender t.target t.value}
  let post ← match t.deploy with
    | some i => create images i paid t
    | none => invoke before paid t
  let settled := setBalance post t.sender
    (post.ledger.balance t.sender + (t.limit - t.used) * t.price)
  if t.balances.length != accounts.length then throw "balance count differs"
  for a in accounts do
    if !t.balances.contains (a, settled.ledger.balance a) then
      throw s!"balance differs for {a.val} (expected {settled.ledger.balance a})"
  return settled

/-- Run a monitor on each checked transaction. It sees both journals, including
the sender's gas settlement. It cannot supply state to the EVM. -/
def monitor {σ : Type} (images : Images) (initial : Balances) (txs : List Transaction)
    (start : σ) (inspect : State → Transaction → State → σ → Except String σ)
    (summary : σ → Option String) : Option (Nat × String) := Id.run do
  let mut model := start
  let accounts := initial.map Prod.fst
  if accounts.eraseDups.length != accounts.length ||
      initial.foldl (fun total row => total + row.2) 0 ≥ EVM.modulus then
    return some (0, "invalid initial balances")
  let funds := fun a : Address => (initial.lookup a).getD 0
  let mut j : State := {ledger := {state := {}, balance := funds}}
  let mut index := 0
  for t in txs do
    index := index + 1
    match checkTx images accounts j t with
    | .error msg => return some (index, msg)
    | .ok next =>
      match inspect j t next model with
      | .error msg => return some (index,msg)
      | .ok s => model := s
      j := next
  return (summary model).map (0, ·)

/-- Replay the supplied history from fresh storage, carrying actual state
    forward. Expected balances are comparisons only. Index zero reports an
    invalid initial allocation, transaction indices start at one. -/
def firstFailure (images : Images) (initial : Balances) (txs : List Transaction) :
    Option (Nat × String) :=
  monitor images initial txs () (fun _ _ _ _ => .ok ()) (fun _ => none)

end FormalEVM.IR.Auto.Batch.ValueReplay
