import FormalEVM.IR.Auto.Batch.ModelReplay
import FormalEVM.IR.Auto.Batch.QueryBudget
import FormalEVM.IR.Auto.Batch.ServiceState
import FormalEVM.IR.Auto.Spec
import FormalEVM.DSL.Bounded
import FormalEVM.IR.Auto.Batch.StaticQueries

/-! Finite replay of local, zero-value providers in a linked network.
Each deployment starts a separate book. Updates from successful siblings
compose, while failure of any enclosing frame rolls back its entire subtree.
Opt-in bounded writers may query isolated ABI views before the first effect. -/
namespace FormalEVM.IR.Auto.Batch.LeafReplay
open World World.Execution
open ServiceState (Book read)

inductive Source where
  | contract (c : DSL.Contract)
  | bounded (p : DSL.Bounded.Program)

def Source.base : Source → DSL.Contract
  | .contract c => c
  | .bounded p => p.base

def Source.runtime : Source → DSL.Contract
  | .contract c => c
  | .bounded p => p.runtime

/-- Use the entire published ABI, even when the local replay profile
    deliberately omits a writer that can query another contract. -/
def Source.functions : Source → List DSL.Signature
  | .contract c => c.abi.functions
  | .bounded p => p.abi.functions

/-- Both supported source languages have named entry points only, with
    no implicit receive or fallback. Reject reserved declarations as well.
    A disabled method, a malformed source declaration or a dynamic input
    is never a static ABI miss. Keep the Solidity trailing-byte convention. -/
def Source.staticMiss (p : Source) (f : Frame) : Bool :=
  let abi := p.functions
  if f.value != 0 || abi.any (fun h =>
      h.name.isEmpty || h.name == "fallback" || h.name == "receive") then false
  else if f.data.length < 4 then true
  else
    match abi.filter (fun h => EVM.methodID h.canonical == EVM.read 4 f.data) with
    | [] => true
    | [h] => h.valid && (f.data.length < 4 + 32 * h.inputs.length ||
        !h.accepts (decode h.inputs.length (f.data.drop 4)))
    | _ => false

structure Model where
  image : Nat
  program : Source
  /-- Constructor parameters compiled into the creation image. -/
  arguments : List DSL.Bounded.Value := []
  slot : DSL.Key → Option Nat
  packed : List (Nat × List DSL.Key × (DSL.State → Nat)) := []
  observed : List DSL.Key := []
  /-- Separate from local route eligibility in universal history proofs. -/
  staticQueries : Bool := false
  /-- A dormant second word of a short string may retain its prior value. -/
  lazyTail : List DSL.Bounded.Field := []

def Model.prepare (m : Model) : Model :=
  let slots := m.observed.map fun k => (k,m.slot k)
  {m with slot := fun k => match slots.lookup k with
    | some v => v
    | none => m.slot k}

inductive Route where
  | method (m : DSL.Method)
  | reader (field : DSL.Bounded.Field)
  | writer (a : DSL.Bounded.Action)

def routes (p : Source) (staticQueries := false) : List (Nat × Route) :=
  p.base.methods.map (fun m => (EVM.methodID m.toSignature.canonical,.method m)) ++
  match p with
  | .contract _ => []
  | .bounded b =>
    (b.readers.map fun (name,field) =>
      (EVM.methodID (DSL.Signature.mk name [] .string .view).canonical,.reader field)) ++
    if staticQueries then b.writers.map fun a => (EVM.methodID a.abi.canonical,.writer a)
    else []

def tags (m : Model) := (routes m.program m.staticQueries).map Prod.fst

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
    let dormant := i.model.lazyTail.any fun field =>
      key == .scalar (field.name ++ "$1") && read i.book (.scalar field.name) ≤ 32
    if dormant && read i.book key != 0 then throw "noncanonical string tail"
    if (!dormant || writes.contains slot) && current slot != read i.book key then
      throw s!"leaf slot {slot} differs"
    used := slot :: used
  for k in writes.eraseDups do
    if !used.contains k && current k != initial k then
      throw s!"unmodelled leaf storage change at slot {k}"

private def validate (books : Books) (j : State) : Except String Unit := do
  for (target,i) in books do storage i (j.ledger.state.current target)

/-- The solver is shared with service replay, including simultaneous credits
and conservation equations. A failed frame commits neither updates nor logs. -/
private def applyPlan (c : DSL.Contract) (owner : Address) (s : Book) (m : DSL.Method)
    (ctx : DSL.Context) (result : Exit) (logs : List EVM.Storage.Log)
    (queries : Option (Frame × StaticQueries.Children) := none) : Except String Book := do
  let entry := {ctx with read := read s}
  let plan ← match queries with
    | some (f,cs) => StaticQueries.execute m entry f cs
    | none => do
      let some plan := m.execute entry | throw "undefined leaf method"
      pure plan
  let mut journal := []
  for e in plan.trace do
    let .log name args := e | do
      if queries.isNone then throw "non-local leaf plan"
      continue
    let [ev] := c.events.filter (·.name == name) | throw "unknown or ambiguous event"
    if ev.indexed.length != ev.inputs.length || ev.indexed.count true > 3 ||
        (Wire.arguments ev.inputs args).isNone then throw "invalid event arguments"
    journal := Auto.encodeLog owner.val ⟨ev,args⟩ :: journal
  match plan.result with
  | .success n =>
    let output ← if m.output == .string then do
      let .text value := m.result | throw "unsupported dynamic output"
      if n != DSL.packUTF8 value then throw "wrong text result"
      let bs := value.toUTF8.toList
      pure (EVM.write 32 32 ++ EVM.write 32 bs.length ++ bs ++
        List.replicate (32 * EVM.words bs.length - bs.length) 0)
    else pure (Auto.response m n)
    if result != .returned output then throw "leaf output differs"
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

def create (m : Model) (sender owner : Address) (input : Bytes) (logs : List EVM.Storage.Log) :
    Except String Instance := do
  if !input.isEmpty then throw "expected a specialized leaf constructor"
  let rs := routes m.program m.staticQueries
  let allTags := m.program.functions.map fun sig => EVM.methodID sig.canonical
  if !m.program.runtime.valid || !allTags.Nodup then throw "invalid leaf program"
  let book ← match m.program with
    | .contract c => do
      if !m.arguments.isEmpty || !m.lazyTail.isEmpty then throw "unexpected leaf arguments"
      -- Contract.initializes imposes the invariant on the post-state.
      -- A nonzero fixed supply need not hold before minting.
      applyPlan c owner [] c.initializer {sender := sender.val} (.returned []) logs
    | .bounded p => do
      if !p.creation.valid || p.constructor.method.name != "constructor" ||
          p.readers.any (fun (_,f) => f.capacity > 64 || !p.fields.contains f) ||
          m.lazyTail.any (fun f => f.capacity ≤ 32 || f.capacity > 64 || !p.fields.contains f) then
        throw "invalid leaf program"
      let some args := p.constructor.args m.arguments | throw "invalid leaf arguments"
      ServiceState.validate p.creation {self := owner.val, balance := 0} []
      applyPlan p.creation owner [] p.constructor.method {sender := sender.val,args} (.returned []) logs
  return ⟨m.prepare,rs,book⟩

private def stringResult (field : DSL.Bounded.Field) (s : Book) : Except String Bytes := do
  let values := field.keys.map fun k => read s (.scalar k)
  let n :: words := values | throw "missing string length"
  let data := words.flatMap (EVM.write 32)
  if n > field.capacity || n > data.length || field.words (data.take n) != values then
    throw "invalid bounded string"
  return EVM.write 32 32 ++ EVM.write 32 n ++ data.take (32 * ((n + 31) / 32))

/-- Wire errors must fail before children or writes. Only a replay from the
actual opening state can distinguish local exhaustion from other exceptions.
An unsupported route still cannot pass as a wire error. -/
private def dispatch (exhausted : Bool) (i : Instance) (f : World.Frame) (result : Exit)
    (logs : List EVM.Storage.Log) (children : StaticQueries.Children) (writes : FrameReplay.Writes)
    (observed : List Observation) : Except String Instance := do
  let clean := (result == .reverted [] || exhausted) && logs.isEmpty && children.isEmpty && observed.isEmpty &&
    writes.persistent.isEmpty && writes.transient.isEmpty
  let reject (reason : String) : Except String Instance := do
    if !i.model.program.staticMiss f then throw reason
    if !clean then throw "malformed leaf did not fail cleanly"
    return i
  if f.value != 0 || f.data.length < 4 then return ← reject "unsupported leaf envelope"
  let some route := i.dispatch.lookup (EVM.read 4 f.data) | reject "unsupported leaf selector"
  if !children.isEmpty && !i.model.staticQueries then throw "unexpected leaf child"
  let queries := if children.isEmpty then none else some (f,children)
  let run (m : DSL.Method) (args : List Nat) : Except String Instance := do
    let ctx : DSL.Context := {sender := f.sender.val,args,static := f.readOnly,read := read i.book}
    if exhausted then
      -- Rollback does not erase external observations.
      if !children.isEmpty then discard <| StaticQueries.execute m ctx f children
      return i
    let book ← applyPlan i.model.program.runtime f.owner i.book m ctx result logs queries
    return {i with book}
  match route with
  | .method m =>
    if f.data.length < 4 + 32 * m.inputs.length then return ← reject "short leaf calldata"
    let args := decode m.inputs.length (f.data.drop 4)
    if !m.toSignature.accepts args then return ← reject "invalid leaf arguments"
    run m args
  | .writer a =>
    let some args ← StaticQueries.decode a (f.data.drop 4) | do
      if !clean then throw "malformed writer did not fail cleanly"
      return i
    run a.method args
  | .reader field =>
    if !children.isEmpty then throw "unexpected reader child"
    if exhausted then return i
    if result != .returned (← stringResult field i.book) || !logs.isEmpty then
      throw "leaf string differs"
    return i

/-- Without an opening EVM state the caller cannot claim gas exhaustion. -/
def invoke (i : Instance) (f : World.Frame) (result : Exit) (logs : List EVM.Storage.Log)
    (children : StaticQueries.Children := []) (writes : FrameReplay.Writes := {})
    (observed : List Observation := []) : Except String Instance :=
  dispatch false i f result logs children writes observed

/-- The executed frame is authoritative (LeafBudget.check_sound). Also
reject mismatched annotations if a caller constructs a node by hand. -/
private def budget (entry : State) (f : Frame) (o : Outcome) (children : StaticQueries.Children)
    (w : FrameReplay.Writes) : Except String Bool := do
  if o.exit != .exception then return false
  if !children.isEmpty then return QueryBudget.verified entry f o children w
  if !LeafBudget.check entry f w then return false
  let pre := entry.ledger.state
  let post := o.pending.ledger.state
  if o.gasLeft != 0 || !o.observed.isEmpty || pre.logs != post.logs || pre.refund != post.refund ||
      entry.ledger.balance f.owner != o.pending.ledger.balance f.owner ||
      w.persistent.any (fun k => pre.current f.owner k != post.current f.owner k) ||
      w.transient.any (fun k => pre.transient f.owner k != post.transient f.owner k) then
    throw "leaf exhaustion receipt differs"
  return true

def visit : Nat → Books → FrameReplay.Node → Except String Books
  | 0,_,_ => .error "leaf frame depth"
  | fuel+1,books,.frame entry f o children writes => do
    if f.owner != f.codeAt then throw "foreign leaf execution context"
    validate books entry
    let mut next := books
    if let some i := books.lookup f.owner then
      for (_, .frame opening child outcome _ _) in children do
        if (books.lookup child.owner).isSome then throw "query into tracked provider"
        validate books opening
        validate books outcome.pending
      let before := entry.ledger.state.logs
      let after := o.pending.ledger.state.logs
      if after.take before.length != before then throw "prior journal changed"
      let exhausted ← budget entry f o children writes
      let updated ← dispatch exhausted i f o.exit (after.drop before.length) children writes o.observed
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

def inspectFrame (models : List Model) (deploy : Option Nat) (sender owner : Address)
    (input : Bytes) (logs : List EVM.Storage.Log) (j : State) (root : Option FrameReplay.Node)
    (books : Books) : Except String Books := do
  if let some frame := root then
    if deploy.isSome then throw "unexpected creation frame"
    return ← visit 1025 books frame
  let some idx := deploy | throw "missing root"
  let mut next := books
  if let some model := models.find? (·.image == idx) then
    next := (owner,← create model sender owner input logs) :: books
  validate next j
  return next

def inspect (models : List Model) (t : ProjectReplay.Transaction) :=
  inspectFrame models t.deploy t.sender t.target t.input t.logs

def missing (models : List Model) (books : Books) : Option String :=
  if models.all (fun m => books.any (·.2.model.image == m.image)) then none
  else some "missing leaf deployment"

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
  else ProjectReplay.monitor annotated [] (inspect models) (missing models) images client txs
    (models.any (·.staticQueries))

end FormalEVM.IR.Auto.Batch.LeafReplay
