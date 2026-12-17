import FormalEVM.IR.Auto.Batch.ModelReplay
import FormalEVM.IR.Auto.Batch.FrameReplay
import FormalEVM.IR.Auto.Batch.ServiceState
import FormalEVM.IR.Auto.Spec
import FormalEVM.DSL.Bounded
import FormalEVM.World.Boundary

/-! Finite replay of local, zero-value Bounded providers in a Fixed network.
Each deployment starts a separate book. Updates from successful siblings
compose, while failure of any enclosing frame rolls back its entire subtree.
Only declared scalar ABI methods and bounded readers are accepted. -/
namespace FormalEVM.IR.Auto.Batch.LeafReplay
open World World.Execution
open ServiceState (Book read)

structure Model where
  image : Nat
  program : DSL.Bounded.Program
  /-- Constructor parameters compiled into the creation image. -/
  arguments : List DSL.Bounded.Value
  slot : DSL.Key → Option Nat
  packed : List (Nat × List DSL.Key × (DSL.State → Nat)) := []
  observed : List DSL.Key := []

abbrev Route := DSL.Method ⊕ DSL.Bounded.Field

def routes (p : DSL.Bounded.Program) : List (Nat × Route) :=
  p.base.methods.map (fun m => (EVM.methodID m.toSignature.canonical,.inl m)) ++
  p.readers.map fun (name,field) =>
    (EVM.methodID (DSL.Signature.mk name [] .string .view).canonical,.inr field)

def tags (m : Model) := (routes m.program).map Prod.fst

structure Instance where
  model : Model
  dispatch : List (Nat × Route)
  book : Book

abbrev Books := List (Address × Instance)

/-- Include initially zero sampled keys, as well as every key written in the
DSL (including zero writes). Reject collisions on this finite domain. -/
def storage (i : Instance) (current : Nat → Nat) (writes : List Nat := [])
    (initial : Nat → Nat := fun _ => 0) : Except String Unit := do
  let mut used := []
  let mut derived := []
  for (slot,keys,pack) in i.model.packed do
    if slot >= EVM.modulus || used.contains slot || keys.any derived.contains then
      throw "invalid packed layout"
    if current slot != pack (read i.book) then throw s!"packed slot {slot} differs"
    used := slot :: used
    derived := keys ++ derived
  for key in (i.model.observed ++ i.book.map Prod.fst).eraseDups do
    if derived.contains key then continue
    let some slot := i.model.slot key | throw "missing leaf slot"
    if slot >= EVM.modulus || used.contains slot then throw "invalid or aliased leaf slot"
    if current slot != read i.book key then throw s!"leaf slot {slot} differs"
    used := slot :: used
  for k in writes.eraseDups do
    if !used.contains k && current k != initial k then
      throw s!"unmodelled leaf storage change at slot {k}"

private def validate (books : Books) (j : State) : Except String Unit := do
  for (target,i) in books do storage i (j.ledger.state.current target)

/-- The solver is shared with service replay, including simultaneous credits
and conservation equations. A failed frame commits neither updates nor logs. -/
private def applyPlan (c : DSL.Contract) (owner : Address) (s : Book) (m : DSL.Method)
    (ctx : DSL.Context) (result : Exit) (logs : List EVM.Storage.Log) : Except String Book := do
  let some plan := m.execute {ctx with read := read s} | throw "undefined leaf method"
  let mut journal := []
  for e in plan.trace do
    let .log name args := e | throw "non-local leaf plan"
    let [ev] := c.events.filter (·.name == name) | throw "unknown or ambiguous event"
    if ev.indexed.length != ev.inputs.length || ev.indexed.count true > 3 ||
        (Wire.arguments ev.inputs args).isNone then throw "invalid event arguments"
    journal := Auto.encodeLog owner.val ⟨ev,args⟩ :: journal
  match plan.result with
  | .success n =>
    if result != .returned (Auto.response m n) then throw "leaf output differs"
    if logs != journal.reverse then throw "leaf logs differ"
    return ← ServiceState.solve c {self := owner.val, balance := 0} s plan.updates
  | .failure reason =>
    let expected ← match reason with
      | .empty => pure (Exit.reverted [])
      | .staticViolation => pure Exit.exception
      | .typed name args => do
        let [err] := c.errors.filter (·.name == name) | throw "unknown or ambiguous error"
        if (Wire.arguments err.inputs args).isNone then throw "invalid error arguments"
        pure (Exit.reverted (Auto.payload err args))
    if result != expected || !logs.isEmpty then throw "leaf failure differs"
    return s

def deployModel (m : Model) (t : ProjectReplay.Transaction) : Except String Instance := do
  let p := m.program
  let rs := routes p
  let allTags := p.abi.functions.map fun sig => EVM.methodID sig.canonical
  if !p.runtime.valid || !p.creation.valid || !allTags.Nodup ||
      p.base.methods.any (·.output == .string) ||
      p.readers.any (fun (_,f) => f.capacity > 64 || !p.fields.contains f) ||
      p.constructor.method.name != "constructor" then throw "invalid leaf program"
  if !t.input.isEmpty then throw "expected a specialized leaf constructor"
  let some args := p.constructor.args m.arguments | throw "invalid leaf arguments"
  ServiceState.validate p.creation {self := t.target.val, balance := 0} []
  let book ← applyPlan p.creation t.target [] p.constructor.method
    {sender := t.sender.val,args} (.returned []) t.logs
  return ⟨m,rs,book⟩

private def stringResult (field : DSL.Bounded.Field) (s : Book) : Except String Bytes := do
  let values := field.keys.map fun k => read s (.scalar k)
  let n :: words := values | throw "missing string length"
  let data := words.flatMap (EVM.write 32)
  if n > field.capacity || n > data.length || field.words (data.take n) != values then
    throw "invalid bounded string"
  return EVM.write 32 32 ++ EVM.write 32 n ++ data.take (32 * ((n + 31) / 32))

def invoke (i : Instance) (f : World.Frame) (result : Exit) (logs : List EVM.Storage.Log) :
    Except String Instance := do
  if f.value != 0 || f.data.length < 4 then throw "unsupported leaf envelope"
  let some route := i.dispatch.lookup (EVM.read 4 f.data) | throw "unsupported leaf selector"
  match route with
  | .inl m =>
    if f.data.length < 4 + 32 * m.inputs.length then throw "short leaf calldata"
    let args := decode m.inputs.length (f.data.drop 4)
    let book ← applyPlan i.model.program.runtime f.owner i.book m
      {sender := f.sender.val,args,static := f.readOnly} result logs
    return {i with book}
  | .inr field =>
    if result != .returned (← stringResult field i.book) || !logs.isEmpty then
      throw "leaf string differs"
    return i

def visit : Nat → Books → FrameReplay.Node → Except String Books
  | 0,_,_ => .error "leaf frame depth"
  | fuel+1,books,.frame entry f o children writes => do
    if f.owner != f.codeAt then throw "foreign leaf execution context"
    validate books entry
    let mut next := books
    if let some i := books.lookup f.owner then
      if !children.isEmpty then throw "unexpected leaf child"
      let before := entry.ledger.state.logs
      let after := o.pending.ledger.state.logs
      if after.take before.length != before then throw "prior journal changed"
      let updated ← invoke i f o.exit (after.drop before.length)
      next := (f.owner, updated) :: books.filter (·.1 != f.owner)
    else
      for (kind,child) in children do
        if kind == .delegateCall then throw "delegate call outside leaf profile"
        next ← visit fuel next child
    if !o.exit.success then next := books
    let post := o.pending.ledger.state
    for (target,i) in next do
      if target == f.owner then
        storage i (post.current target) writes.persistent (entry.ledger.state.current target)
        for k in writes.transient.eraseDups do
          if post.transient target k != entry.ledger.state.transient target k then
            throw s!"unrestored leaf transient storage at slot {k}"
      else
        storage i (post.current target)
    return next

def inspect (models : List Model) (t : ProjectReplay.Transaction) (j : State)
    (root : Option FrameReplay.Node) (books : Books) : Except String Books := do
  if let some frame := root then return ← visit 1025 books frame
  let some idx := t.deploy | throw "missing root"
  let mut next := books
  if let some model := models.find? (·.image == idx) then
    next := (t.target,← deployModel model t) :: books
  validate next j
  return next

/-- FrameReplay.run_result identifies the projected execution with the World
machine. No frame data or intermediate storage comes from the receipt. -/
def run (j : State) (f : World.Frame) : Option (Outcome × FrameReplay.Node) := do
  let r ← FrameReplay.run j f
  return (r.result,.frame j f r.result r.children r.writes)

def annotated : ProjectReplay.Runner FrameReplay.Node where
  invoke := run
  erase j f := by
    rw [← FrameReplay.run_result]
    unfold run
    cases FrameReplay.run j f <;> rfl

def firstDivergence {σ : Type} (models : List Model) (images : ProjectReplay.Images)
    (client : ProjectReplay.Model σ) (txs : List ProjectReplay.Transaction) :
    Option (Nat × String) :=
  if models.isEmpty || !(models.map Model.image).Nodup then some (0,"invalid leaf models")
  else ProjectReplay.monitor annotated [] (inspect models) (fun books =>
    if models.all (fun m => books.any (·.2.model.image == m.image)) then none
    else some "missing leaf deployment") images client txs

end FormalEVM.IR.Auto.Batch.LeafReplay
