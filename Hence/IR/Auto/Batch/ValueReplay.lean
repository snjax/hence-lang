import Hence.IR.Auto.ServiceJournal
import Hence.IR.Auto.Batch.FrameReplay
import Hence.IR.Auto.Batch.ProjectReplay

/-! Finite Cancun histories with ETH transfers. The input fixes initial balances,
effective gas prices, timestamps, fresh addresses and valid transaction envelopes.
No precompiles, external block rewards or outside activity. Only
local constructors are supported. Runtime frames use the shared world machine. -/
namespace Hence.IR.Auto.Batch.ValueReplay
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
  depth : Nat
  deriving DecidableEq

def child (o : Observation) (depth : Nat) : Child :=
  ⟨o.kind, o.frame.sender, o.frame.codeAt, o.frame.data, o.exit,
    o.frame.gas, o.frame.gas - o.gasLeft, depth⟩

def edge (kind : Kind) (depth : Nat) : FrameReplay.Node → Child
  | .frame _ f a _ _ => child ⟨kind,f,a.exit,a.gasLeft⟩ depth

/-- Depth disambiguates repeated callers. The receipt length only bounds
traversal here. It cannot truncate an actual execution. -/
private def flatten : Nat → Nat → List (Kind × FrameReplay.Node) → Except String (List Child)
  | 0, _, [] => pure []
  | 0, _, _ => throw "child depth exceeds receipt"
  | fuel+1, depth, nodes => do
    let mut acc := []
    for (k,n) in nodes do
      let .frame _ _ _ nested _ := n
      acc := acc ++ [edge k depth n] ++ (← flatten fuel (depth+1) nested)
    return acc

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
  access : EVM.Deployment.AccessList := []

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
      t.sender.val t.target.val t.value t.limit t.access | throw "local creation failed"
  if code != image || t.result != .returned code then throw "runtime differs"
  if gas != t.used then throw s!"creation used {gas} gas"
  if post.logs != t.logs || !t.children.isEmpty then throw "creation effects differ"
  return Creation.activate t.target code post j.ledger {}

private def invoke (j : State) (t : Transaction) :
    Except String (State × Option FrameReplay.Node) := do
  let some req := ServiceReplay.Request.funded t.sender t.target t.value t.input t.limit
      t.price t.now t.access | throw "intrinsic gas"
  let paid := req.credit j
  let f := req.frame
  let some run := FrameReplay.run paid f | throw "unsupported execution"
  let a := run.result
  if a.exit != t.result then throw "exit differs"
  if a.observed.length != t.children.length then throw "child count differs"
  let actual ← flatten t.children.length 1 run.children
  if actual.length != t.children.length then throw "frame count differs"
  for o in a.observed, c in t.children, node in actual, i in [:t.children.length] do
    if child o c.depth != c || node != c then
      throw s!"child {i} differs (depth {node.depth}, forwarded {o.frame.gas}, used {o.frame.gas - o.gasLeft})"
  -- The frame checkpoint already includes msg.value. Roll it back as well
  -- on a root failure, leaving only the prepaid gas outside the checkpoint.
  let post := a.finish (req.before j)
  if post.ledger.state.logs != t.logs then throw "logs differ"
  let gas := req.used a post
  if gas != t.used then throw s!"call used {gas} gas"
  return (req.settle j a,some (.frame paid f a run.children run.writes))

/-- The supplied effective price buys the gas limit before execution. At
    settlement only used gas is charged. The fee recipient lies outside the
    trace. The nonce field marks account liveness only, including a sender
    spending its full balance, so value CALLs pay the correct account cost. -/
def checkTx (images : Images) (accounts : List Address) (j : State) (t : Transaction) :
    Except String (State × Option FrameReplay.Node) := do
  if !Access.valid t.access || Calls.precompile t.target || Calls.precompile t.sender || j.ledger.code t.sender != [] then
    throw "invalid account"
  if !accounts.contains t.sender || !accounts.contains t.target ||
      !t.children.all (fun c => accounts.contains c.sender && accounts.contains c.target) then
    throw "account outside initial balances"
  if t.limit ≥ 2^64 || t.used > t.limit || t.price ≥ EVM.modulus then throw "invalid gas fields"
  let upfront := t.limit * t.price
  let funds := j.ledger.balance t.sender
  if funds < upfront + t.value then throw "insufficient balance"
  let (settled,root) ← match t.deploy with
    | some i => do
      let o := Access.opening t.sender t.target t.now t.access
      let opened := o.enter (setBalance j t.sender (funds - upfront))
      let before := {opened with ledger := {opened.ledger with
        nonce := fun a => if a = t.sender then 1 else j.ledger.nonce a}}
      let paid := {before with ledger := before.ledger.transfer t.sender t.target t.value}
      let post ← create images i paid t
      pure (setBalance post t.sender
        (post.ledger.balance t.sender + (t.limit - t.used) * t.price),none)
    | none => invoke j t
  if t.balances.length != accounts.length then throw "balance count differs"
  for a in accounts do
    if !t.balances.contains (a, settled.ledger.balance a) then
      throw s!"balance differs for {a.val} (expected {settled.ledger.balance a})"
  return (settled,root)

/-- A successful installation sets every persistent key of its target. Gas
    prepayment, value transfer and settlement leave all other code and
    persistent storage untouched. With zero call value, no balance can
    increase, including that of the sender after the gas refund. -/
theorem createEffect {imgs : Images} {accounts : List Address} {j k : State}
    {t : Transaction} {n : Nat} {root : Option FrameReplay.Node}
    {boot image : Bytes} (kind : t.deploy = some n) (selected : imgs[n]? = some (boot,image))
    (ok : checkTx imgs accounts j t = .ok (k,root)) :
    ∃ post gas, EVM.Deployment.run (boot ++ t.input) t.sender.val t.target.val t.value t.limit t.access =
        .created image post gas ∧
      k.ledger.code t.target = image ∧ k.ledger.state.current t.target = post.current ∧
      (∀ x, x ≠ t.target → k.ledger.code x = j.ledger.code x ∧
        k.ledger.state.current x = j.ledger.state.current x) ∧
      (t.value = 0 → ∀ x, k.ledger.balance x ≤ j.ledger.balance x) := by
  simp only [checkTx,kind,Except.bind,bind,pure,throw,throwThe,MonadExceptOf.throw,Except.pure] at ok
  repeat' (split at ok <;> try contradiction)
  rename_i _ step _ _ _ _
  simp only [create,selected,Except.bind,bind,pure,throw,throwThe,MonadExceptOf.throw,Except.pure] at step
  repeat' (split at step <;> try contradiction)
  cases ok
  cases step
  rename_i code post gas ran matched _ _ _
  simp at matched
  rw [← matched.1]
  refine ⟨post,gas,ran,?_⟩
  simp only [setBalance,Creation.activate,Opening.enter,↓reduceIte,true_and]
  constructor
  · intro x away
    simp [away,Calls.Ledger.transfer]
    split <;> exact ⟨rfl,rfl⟩
  · intro zero x
    simp only [zero,Calls.Ledger.transfer,true_or,ite_true]
    split
    · subst x
      have enough : ¬ j.ledger.balance t.sender < t.limit * t.price + t.value := by assumption
      have refund := Nat.mul_le_mul_right t.price (Nat.sub_le t.limit t.used)
      omega
    · exact Nat.le_refl _

/-- The checked allocation at the beginning of a fresh history. -/
def openLedger (initial : Balances) : Option State :=
  let accounts := initial.map Prod.fst
  if accounts.eraseDups.length != accounts.length ||
      initial.foldl (fun total row => total + row.2) 0 ≥ EVM.modulus then none
  else some {ledger := {state := {}, balance := fun a => (initial.lookup a).getD 0}}

/-- Run a monitor on each checked transaction. It sees journal checkpoints for
every frame and the state after gas settlement. It cannot supply state to the EVM. -/
def monitor {σ : Type} (images : Images) (initial : Balances) (txs : List Transaction)
    (start : σ) (inspect : Transaction → State → Option FrameReplay.Node → σ → Except String σ)
    (summary : σ → Option String) : Option (Nat × String) := Id.run do
  let mut model := start
  let accounts := initial.map Prod.fst
  let some fresh := openLedger initial | return some (0, "invalid initial balances")
  let mut j := fresh
  let mut index := 0
  for t in txs do
    index := index + 1
    match checkTx images accounts j t with
    | .error msg => return some (index, msg)
    | .ok (next,root) =>
      match inspect t next root model with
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

end Hence.IR.Auto.Batch.ValueReplay
