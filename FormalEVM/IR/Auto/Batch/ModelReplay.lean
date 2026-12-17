import FormalEVM.IR.Auto.Batch.QueryBudget
import FormalEVM.IR.Auto.Batch.ProjectReplay
import FormalEVM.IR.Auto.Remote.Sequence.Core

/-! Replay both the EVM and the Fixed source on every client invocation. The
source consumes only the child exits, checking the requested ABI, mode, target
and arguments itself. Compare the client's committed scalar fields and any
chosen indexed cells after creation, other calls, successes and rollbacks. -/
namespace FormalEVM.IR.Auto.Batch.ProjectReplay
open World World.Execution DSL.Fixed FrameProof

structure Model (σ : Type) where
  ctor : Constructor σ
  methods : List (Endpoint σ)
  slots : σ → List Nat
  cells : σ → List (Nat × Nat) := fun _ => []
  errors : List ErrorDecl := []

variable {σ : Type}

/-- A binary table is keyed by the actual source ABI. For the address book
observe all participants and address-sized argument words, including those
in denied or reverted calls. This finite check complements the representation
theorems, which use a symbolic address tail of length 2^160. -/
def withTables (m : Model σ) (balance : σ → Nat → Nat) (pairs : σ → Nat → Nat → Nat)
    (rd wr : List Nat) (txs : List Transaction) : Model σ :=
  let calls := requests txs 0
  let addrs := ((txs.flatMap fun t => [t.sender.val,t.target.val]) ++
    calls.flatMap fun q => (decode ((q.data.length - 4) / 32) (q.data.drop 4)).filter (· < 2^160)
    ).eraseDups
  let keys := (PairScope.collect m.methods rd wr (calls.map PairScope.probe)).eraseDups
  let digests := keys.map fun k => (LP.limit k.1 k.2,k)
  {m with cells := fun s =>
    (addrs.map fun a => ((m.slots s).length + a,balance s a)) ++
    digests.map fun (h,k) => (h,pairs s k.1 k.2)}

/-- Consume exactly the observations that occurred. Only a caller with
    independent evidence of exhaustion may stop at an unfinished request. -/
def consume (caller : Address) (flow : Flow (Result σ)) :
    List Child → Except String (Flow (Result σ))
  | [] => .ok flow
  | c :: cs => do
    let .call req k := flow | throw "extra child"
    if c.sender != caller || c.target.val != req.target || c.input != Remote.calldata req ||
        c.kind != (if req.method.view then .staticCall else .call 0) then
      throw "DSL child differs"
    let reply := if req.method.view then Remote.decode c.result else Remote.Token.decode c.result
    consume caller (k reply) cs

def context (t : Transaction) : Context := ⟨t.sender.val,t.target.val,t.now.val⟩

def dispatch (routes : List (Nat × Endpoint σ)) (s : σ) (t : Transaction) : Flow (Result σ) :=
  let tag := EVM.read 4 t.input
  match routes.filter (·.1 == tag) with
  | [(_, d)] =>
    if t.input.length < d.header.size then .fail
    else d.admit s (context t) (decode d.header.layout.length (t.input.drop 4))
  | _ => .fail

def stepModel (routes : List (Nat × Endpoint σ)) (s : σ) (t : Transaction)
    (errors : List ErrorDecl := []) : Except String σ := do
  unless ErrorDecl.catalogValid errors do throw "invalid DSL error ABI"
  let out ← consume t.target (dispatch routes s t) t.children
  match out with
  | .fail | .reason _ =>
    let reason ← match out with
      | .reason m => do
        unless m.declared errors do throw "undeclared DSL error"
        pure (Remote.Sequence.reasonData m)
      | _ => pure []
    if t.result != .reverted reason || !t.logs.isEmpty then throw "DSL revert differs"
    return s
  | .done r =>
    if t.result != .returned (encode r.values) then throw "DSL output differs"
    let own := t.logs.filter (·.address == t.target.val)
    if own != r.logs.map (Eventful.encodeLog t.target.val) then throw "DSL events differ"
    return r.state
  | .call .. => throw "missing DSL child"

def checkStorage (m : Model σ) (s : σ) (read : Nat → Nat) : Except String Unit := do
  for (v, i) in (m.slots s).zipIdx do
    if read i != v then throw s!"DSL scalar slot {i} differs"
  for (k, v) in m.cells s do
    if read k != v then throw s!"DSL indexed slot {k} differs"

/-- A provider may query deployed client views from a direct call. The machine
has already matched these children against the receipt. Only isolated views,
with no changes to the observed client state, are admitted here. -/
def checkViews (routes : List (Nat × Endpoint σ)) (m : Model σ) (a : Address) (s : σ)
    (t : Transaction) : Except String Unit := do
  for c in t.children do
    if c.target == a then
      if c.sender != t.target || c.kind != .staticCall then throw "expected static view"
      let [(_,d)] := routes.filter (·.1 == EVM.read 4 c.input) | throw "unknown nested selector"
      if !d.header.view || c.input.length < d.header.size then throw "invalid nested view"
      let next ← stepModel routes s {t with
        target := a, sender := c.sender, input := c.input
        result := c.result, children := [], logs := []} m.errors
      if m.slots next != m.slots s || m.cells next != m.cells s then
        throw "nested view changes client state"

/-- FrameReplay.run_result identifies the projected execution with the World
machine. No frame data or intermediate storage comes from the receipt. -/
def runTree (j : State) (f : World.Frame) : Option (Outcome × FrameReplay.Node) := do
  let r ← FrameReplay.run j f
  return (r.result,.frame j f r.result r.children r.writes)

def annotated : ProjectReplay.Runner FrameReplay.Node where
  invoke := runTree
  erase j f := by
    rw [← FrameReplay.run_result]
    unfold runTree
    cases FrameReplay.run j f <;> rfl

/-- A missing return word never licenses a fabricated reply. The concrete
    parent execution must reproduce both failures, including the child's
    exact gas allocation and LeafBudget check at its actual entry state.
    Keep ordinary receipt-only view checking strict. -/
def checkTreeViews (routes : List (Nat × DSL.Fixed.Endpoint σ))
    (m : Model σ) (client : Address) (s : σ) (t : Transaction)
    (entry : State) (parent : Frame) (r : FrameReplay.Run) : Except String Unit := do
  if !t.children.any (fun c => c.target == client && c.result == .exception) then
    return ← checkViews routes m client s t
  let [(.staticCall,.frame j f o [] _)] := r.children
    | throw "expected one exhausted view"
  if f.owner != client || f.codeAt != client || f.sender != parent.owner ||
      f.value != 0 || !f.readOnly || o.exit != .exception || o.gasLeft != 0 ||
      !QueryBudget.verified entry parent r.result r.children r.writes then
    throw "unverified nested exhaustion"
  let [(_,d)] := routes.filter (·.1 == EVM.read 4 f.data) | throw "unknown nested selector"
  let args := decode d.header.layout.length (f.data.drop 4)
  if !d.header.view || f.data.length < d.header.size || !d.header.accepts args then
    throw "invalid nested view"
  checkStorage m s (j.ledger.state.current client)
  checkStorage m s (o.pending.ledger.state.current client)

/-- An interrupted call has no source return value and commits no source
    transition. Check every external request already made, even if the
    machine ran out of gas before reaching the next one in the DSL. Only
    the machine supplies the entry state and the tree for this path. -/
def stepTree (routes : List (Nat × DSL.Fixed.Endpoint σ))
    (s : σ) (t : Transaction) (entry : State) (f : Frame) (r : FrameReplay.Run)
    (errors : List ErrorDecl := []) : Except String σ := do
  if r.result.exit != .exception then
    -- A parent can handle a child's exhaustion and still have gas left.
    -- Neither an invalid instruction nor a static write is evidence of OOG.
    for (_, .frame j g o cs w) in r.children do
      if o.exit == .exception && !QueryBudget.rolledBack false j g o cs w then
        throw "unverified child exhaustion"
    return ← stepModel routes s t errors
  if !QueryBudget.rolledBack true entry f r.result r.children r.writes then
    throw "unverified client exhaustion"
  discard <| consume t.target (dispatch routes s t) t.children
  return s

/-- The receipt must match the complete machine outcome before the client
    can use the machine's tree as evidence for a rolled-back transition. -/
def monitor {β : Type}
    (initial : β) (visit : Transaction → State → Option FrameReplay.Node → β → Except String β)
    (checkFinal : β → Option String) (images : Images) (m : Model σ) (txs : List Transaction)
    (views : Bool := false) : Option (Nat × String) := Id.run do
  if !ErrorDecl.catalogValid m.errors then return some (0,"invalid DSL error ABI")
  let routes := m.methods.map fun d => (EVM.methodID d.header.canonical, d)
  let mut j := openingLedger txs
  let mut books := initial
  let mut client : Option (Address × σ) := none
  for (t, i) in txs.zipIdx 1 do
    let tree ← match checkUsing annotated images j t with
    | .error msg => return some (i,msg)
    | .ok (next,trace) =>
      j := next
      match visit t j trace books with
      | .error msg => return some (i,msg)
      | .ok b => books := b
      pure trace
    if t.deploy == some 0 then
      if client.isSome then return some (i,"duplicate client")
      let args := decode (m.ctor.inputs.flatMap Field.layout).length t.input
      let .done s := m.ctor.init (context t) args | return some (i,"DSL constructor failed")
      client := some (t.target,s)
    else if let (none, some (a,s)) := (t.deploy,client) then
      let some (.frame entry f o cs w) := tree | return some (i,"missing execution tree")
      let r : FrameReplay.Run := ⟨o,cs,w⟩
      if t.target == a then
        match stepTree routes s t entry f r m.errors with
        | .error msg => return some (i,msg)
        | .ok r => client := some (a,r)
      else if views then
        if let .error msg := checkTreeViews routes m a s t entry f r then return some (i,msg)
    if let some (a,s) := client then
      if let .error msg := checkStorage m s (j.ledger.state.current a) then
        return some (i,msg)
  if client.isNone then return some (0,"missing client")
  return (checkFinal books).map fun msg => (txs.length,msg)

def firstDivergence (images : Images) (m : Model σ) (txs : List Transaction) :
    Option (Nat × String) :=
  monitor () (fun _ _ _ _ => .ok ()) (fun _ => none) images m txs

end FormalEVM.IR.Auto.Batch.ProjectReplay
