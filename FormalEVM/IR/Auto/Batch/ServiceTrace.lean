import FormalEVM.World.Gate
import FormalEVM.IR.Auto.Batch.ServiceEffects
import FormalEVM.IR.Auto.Batch.QueryBudget
import FormalEVM.IR.Auto.Batch.ServiceState

/-! Check the DSL at the boundaries of actual World frames. The machine
provides the caller, static mode, ETH balance, logs and storage at each
checkpoint. Discard changes to the model on every failed frame, even when
its parent continues. A closed service must refuse a recursive entry. -/
namespace FormalEVM.IR.Auto.Batch.ServiceTrace
open World ValueReplay ServiceState

structure Layout where
  slot : DSL.Key → Option Nat
  derived : List DSL.Key := []
  observed : List DSL.Key := []

/-- Hash the known cells once per history. Any extra cells discovered while
solving still go through the original slot function. -/
def Layout.prepare (l : Layout) : Layout :=
  let slots := l.observed.map fun k => (k,l.slot k)
  {l with slot := fun k => match slots.lookup k with
    | some v => v
    | none => l.slot k}

abbrev Books := List (Address × Book)

private def ordered (plan : DSL.Service.Plan) (own : List EVM.Storage.Log)
    (nested : List (List EVM.Storage.Log)) : Except String (List EVM.Storage.Log) := do
  let mut logs := []
  let mut events := own
  let mut replies := nested
  for effect in plan.trace do
    match effect with
    | .log .. =>
      let x :: xs := events | throw "missing service event"
      logs := logs ++ [x]
      events := xs
    | .call .. =>
      let x :: xs := replies | throw "missing child events"
      logs := logs ++ x
      replies := xs
  if !events.isEmpty || !replies.isEmpty then throw "extra service events"
  return logs

private def storage (l : Layout) (book : Book) (actual : Nat → Nat)
    (writes : List Nat := []) (initial : Nat → Nat := fun _ => 0) : Except String Unit := do
  let mut slots := []
  for k in (l.observed ++ book.map Prod.fst).eraseDups do
    let some slot := l.slot k | do
      if l.derived.contains k then continue
      throw s!"unbound key {repr k}"
    if slot ≥ EVM.modulus || slots.contains slot then throw "invalid or aliased service slot"
    slots := slot :: slots
    if actual slot != read book k then throw s!"storage differs at {repr k}"
  for k in writes.eraseDups do
    if !slots.contains k && actual k != initial k then
      throw s!"unmodelled storage change at slot {k}"

private def journal : FrameReplay.Node → List EVM.Storage.Log
  | .frame entry _ outcome _ _ =>
    if outcome.exit.success then
      outcome.pending.ledger.state.logs.drop entry.ledger.state.logs.length
    else []

/-- A recursive entry, including a static view, must stop at the closed gate.
Do not decode the intermediate state as a committed service book. -/
private def refusal (node : FrameReplay.Node) : Bool :=
  let .frame entry f a cs _ := node
  let denied := World.Execution.Gate.refusal entry f.gas
  entry.ledger.state.transient f.owner 0 != 0 && cs.isEmpty &&
    a.exit == denied.exit && a.gasLeft == denied.gasLeft

def visit (p : DSL.Service.Program) (l : Layout) (selector : String → Nat) :
    Nat → List Address → Books → FrameReplay.Node → Except String Books
  | 0, _, _, _ => throw "service nesting exceeds receipt"
  | fuel+1, stack, books, node => do
    let .frame entry f a cs writes := node
    let owner := f.owner
    if f.codeAt != owner then throw "foreign code in service replay"
    let old := books.lookup owner
    if old.isSome && stack.contains owner then
      unless refusal node do throw "recursive entry bypassed service gate"
      return books
    let mut nested := books
    for (kind,child) in cs do
      if kind == .delegateCall then throw "delegatecall in service replay"
      nested ← visit p l selector fuel (owner::stack) nested child
    let some book := old | return if a.exit.success then nested else books
    let ledger := entry.ledger
    let ctxBalance := ledger.balance owner
    if ctxBalance ≥ EVM.modulus || ctxBalance < f.value then throw "invalid ambient balance"
    let ambient : DSL.Ambient := ⟨owner.val,ctxBalance,ledger.state.timestamp.val,f.value⟩
    let (target,args) := p.route selector (f.data.map UInt8.toNat)
    let ctx : DSL.Context := {sender := f.sender.val, read := read book, args, static := f.readOnly}
    storage l book (ledger.state.current owner)
    validate p.base.contract ambient book
    let children := cs.map fun (k,n) => edge k (stack.length+1) n
    -- Only the original EVM run can justify stopping before the next DSL
    -- request. An invalid instruction or a static write cannot pass the retry.
    -- Roll back the child books as well, after checking their own visits.
    if a.exit == .exception then
      if a.gasLeft != 0 then throw "gas left after service exception"
      if QueryBudget.rolledBack true entry f a cs writes then
        ServiceEffects.checkPrefix p target ambient ctx owner children
        storage l book (a.pending.ledger.state.current owner)
        return books
    let plan ← ServiceEffects.execute p target ambient ctx children
    let logs := journal node
    let own := logs.filter (·.address == owner.val)
    ServiceEffects.check p owner children own a.exit plan f.readOnly
    if !a.exit.success then return books
    let next ← solve p.base.contract ambient book plan.updates
    if logs != (← ordered plan own (cs.map fun (_,n) => journal n)) then
      throw "service event order differs"
    let post := a.pending.ledger.state
    storage l next (post.current owner) writes.persistent (ledger.state.current owner)
    for k in writes.transient.eraseDups do
      if post.transient owner k != ledger.state.transient owner k then
        throw s!"unrestored transient storage at slot {k}"
    return (owner,next) :: nested.filter (·.1 != owner)

def inspect (p : DSL.Service.Program) (l : Layout) (selector : String → Nat)
    (t : Transaction) (next : World.Execution.State) (root : Option FrameReplay.Node)
    (books : Books) : Except String Books := do
  let mut result := books
  if t.deploy == some 0 then
    if !t.input.isEmpty || t.value != 0 || !t.logs.isEmpty then throw "expected empty creation"
    validate p.base.contract ⟨t.target.val,next.ledger.balance t.target,t.now.val,0⟩ []
    result := (t.target,[]) :: books
  else if t.deploy.isNone then
    let some node := root | throw "missing invocation"
    result ← visit p l selector (t.children.length+1) [] books node
  for (addr,book) in result do
    storage l book (next.ledger.state.current addr)
  return result

/-- All contracts created from image zero are instances of the same service.
Check their calls (including nested ones), queried storage and receipt events.
Other contracts execute their actual bytecode and supply only checked answers. -/
def withPeers {σ : Type} (images : Images) (p : DSL.Service.Program) (l : Layout)
    (initial : Balances) (txs : List Transaction) (start : σ)
    (peers : Transaction → World.Execution.State → Option FrameReplay.Node → σ → Except String σ)
    (checkEnd : σ → Option String) : Option (Nat × String) :=
  let tags := p.canonical.map fun name => (name,EVM.methodID name)
  let selector := fun name => (tags.lookup name).getD (2^32)
  if !p.valid || (tags.map Prod.snd).eraseDups.length != tags.length then
    some (0,"invalid service or colliding selectors")
  else
    let service := inspect p l.prepare selector
    monitor images initial txs ([],start) (fun t j frame state => do
      let books ← service t j frame state.1
      let models ← peers t j frame state.2
      return (books,models))
      (fun (books,models) => if books.isEmpty then some "missing service creation" else checkEnd models)

def firstDivergence (images : Images) (p : DSL.Service.Program) (l : Layout)
    (initial : Balances) (txs : List Transaction) : Option (Nat × String) :=
  withPeers images p l initial txs () (fun _ _ _ _ => .ok ()) (fun _ => none)

end FormalEVM.IR.Auto.Batch.ServiceTrace
