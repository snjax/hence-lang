import FormalEVM.IR.Auto.Batch.ServiceEffects
import FormalEVM.IR.Auto.Batch.ServiceState

/-! Replay ETH transactions against the service DSL, including nested entry
from a different contract. The EVM supplies a checked preorder of entered
calls. Without DELEGATECALL or repeated owners on the active stack, sender
identifies one parent. Popped frames commit or discard a private copy of the
model, payments and logs. Unsupported shapes fail closed. -/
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

structure Model where
  books : Books := []
  ledger : Calls.Ledger Unit := {state := ()}

structure Frame where
  edge : Child
  before : Model
  balance : Nat
  readOnly : Bool
  children : List (Child × List EVM.Storage.Log) := []

private def payment : Kind → Except String Nat
  | .call n => pure n
  | .staticCall => pure 0
  | .delegateCall => throw "delegatecall in service replay"

private def enter (s : Model) (e : Child) (static : Bool) : Except String (Frame × Model) := do
  let wei ← payment e.kind
  if wei > s.ledger.balance e.sender || (static && wei != 0) then throw "invalid ETH payment"
  let ledger := s.ledger.transfer e.sender e.target wei
  return (⟨e,s,ledger.balance e.target,static || e.kind == .staticCall,[]⟩,{s with ledger})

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

private def close (p : DSL.Service.Program) (selector : String → Nat)
    (now : Nat) (s : Model) (f : Frame) : Except String (Model × List EVM.Storage.Log) := do
  let e := f.edge
  let owner := e.target
  let nested := f.children.reverse
  let some old := f.before.books.lookup owner |
    return if e.result.success then (s,nested.flatMap Prod.snd) else (f.before,[])
  let children := nested.map Prod.fst
  let (target,args) := p.route selector (e.input.map UInt8.toNat)
  let ctx : DSL.Context := {sender := e.sender.val, read := read old, args, static := f.readOnly}
  let a : DSL.Ambient := ⟨owner.val,f.balance,now,← payment e.kind⟩
  if a.balance ≥ EVM.modulus || a.balance < a.value then throw "invalid ambient balance"
  validate p.base.contract a old
  let plan ← ServiceEffects.execute p target a ctx children
  let own ← ServiceEffects.emitted p owner plan
  ServiceEffects.check p owner children own e.result plan f.readOnly
  if !e.result.success then return (f.before,[])
  let next ← solve p.base.contract a old plan.updates
  let logs ← ordered plan own (nested.map Prod.snd)
  let books := (owner,next) :: s.books.filter (·.1 != owner)
  return ({s with books},logs)

private def unwind (p : DSL.Service.Program) (selector : String → Nat) (now : Nat)
    (owner : Option Address) (s : Model) (stack : List Frame) :
    Except String (Model × List Frame × List EVM.Storage.Log) := do
  let mut pending := stack
  let mut current := s
  for _ in stack do
    let f :: fs := pending | throw "empty service stack"
    if some f.edge.target == owner then return (current,pending,[])
    let (post,logs) ← close p selector now current f
    current := post
    match fs with
    | [] =>
      if owner.isSome then throw "missing call parent"
      return (post,[],logs)
    | parent :: tail =>
      pending := {parent with children := (f.edge,logs) :: parent.children} :: tail
  throw "unclosed service stack"

def invoke (p : DSL.Service.Program) (selector : String → Nat) (j : World.Execution.State)
    (t : Transaction) (books : Books) : Except String Model := do
  let balance := fun a => j.ledger.balance a - if a == t.sender then t.limit * t.price else 0
  let root : Child := ⟨.call t.value,t.sender,t.target,t.input,t.result,t.limit,t.used⟩
  let (f,init) ← enter {books,ledger := {state := (),balance}} root false
  let mut state := init
  let mut stack := [f]
  for c in t.children do
    let (s,ancestors,_) ← unwind p selector t.now.val (some c.sender) state stack
    let parent :: _ := ancestors | throw "missing call parent"
    if ancestors.any (·.edge.target == c.target) then throw "recursive service frame"
    let (child,entered) ← enter s c parent.readOnly
    stack := child :: ancestors
    state := entered
  let (post,_,logs) ← unwind p selector t.now.val none state stack
  if logs != t.logs.filter (fun item => books.any (·.1.val == item.address)) then
    throw "committed service logs differ"
  return post

private def storage (l : Layout) (book : Book) (actual : Nat → Nat) : Except String Unit := do
  let mut slots := []
  for k in (l.observed ++ book.map Prod.fst).eraseDups do
    let some slot := l.slot k | do
      if l.derived.contains k then continue
      throw s!"unbound key {repr k}"
    if slot ≥ EVM.modulus || slots.contains slot then throw "invalid or aliased service slot"
    slots := slot :: slots
    if actual slot != read book k then throw s!"storage differs at {repr k}"

def inspect (p : DSL.Service.Program) (l : Layout) (selector : String → Nat)
    (j : World.Execution.State) (t : Transaction) (next : World.Execution.State) (books : Books) :
    Except String Books := do
  let mut result := books
  if t.deploy == some 0 then
    if !t.input.isEmpty || t.value != 0 || !t.logs.isEmpty then throw "expected empty creation"
    validate p.base.contract ⟨t.target.val,next.ledger.balance t.target,t.now.val,0⟩ []
    result := (t.target,[]) :: books
  else if t.deploy.isNone then
    let post ← invoke p selector j t books
    for (addr,_) in books do
      if post.ledger.balance addr != next.ledger.balance addr then throw "service ETH differs"
    result := post.books
  for (addr,book) in result do
    storage l book (next.ledger.state.current addr)
  return result

/-- All contracts created from image zero are instances of the same service.
Check their calls (including nested ones), queried storage and receipt events.
Other contracts execute their actual bytecode and supply only checked answers. -/
def firstDivergence (images : Images) (p : DSL.Service.Program) (l : Layout)
    (initial : Balances) (txs : List Transaction) : Option (Nat × String) :=
  let tags := p.canonical.map fun name => (name,EVM.methodID name)
  let selector := fun name => (tags.lookup name).getD (2^32)
  if !p.valid || (tags.map Prod.snd).eraseDups.length != tags.length then
    some (0,"invalid service or colliding selectors")
  else monitor images initial txs [] (inspect p l.prepare selector)
    (fun books => if books.isEmpty then some "missing service creation" else none)

end FormalEVM.IR.Auto.Batch.ServiceTrace
