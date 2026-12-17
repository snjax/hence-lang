import FormalEVM.IR.Auto.Batch.ValueReplay
import FormalEVM.IR.ServiceCall
import FormalEVM.IR.Auto.Spec
import FormalEVM.World.Boundary
import FormalEVM.World.Send

/-! Match the two observable projections of a service plan. Entered calls
    remain observable on failure. Only committed logs appear in receipts.
    The caller supplies the direct children and the logs of this frame. -/
namespace FormalEVM.IR.Auto.Batch.ServiceEffects
open DSL.Service (Answer Invocation Plan Program)
open ValueReplay (Child)

private def sendAnswer (result : World.Exit) : Answer :=
  .send result.success (World.Calls.data result)

/-- Propose answers before executing the DSL. A word here is only a hint.
    The invoked signature in the resulting plan determines the actual decoder. -/
def answers (children : List Child) : List Answer :=
  children.map fun c => if c.input.isEmpty then sendAnswer c.result
    else .abi (World.Wire.decode .uint c.result).reply

private def decode (c : Child) : Invocation → Answer
  | .send .. => sendAnswer c.result
  | .abi _ _ sig .. => .abi (World.Wire.decode sig.output c.result).reply

private def aligned : List Child → List DSL.Service.Effect → Bool
  | [], [] => true
  | cs, .log .. :: tail => aligned cs tail
  | c :: cs, .call i a :: tail => a == decode c i && aligned cs tail
  | _, _ => false

/-- A failing probe exposes the next invocation with its declared ABI. The
    source must consume all earlier (real) replies and the probe itself. -/
private def nextInvocation (run : List Answer → Option Plan) (known : List Answer)
    (c : Child) : Except String Invocation := do
  let probe : Answer := if c.input.isEmpty then .send false [] else .abi .reverted
  let some plan := run (known ++ [probe]) | throw s!"unexpected child at index {known.length}"
  let some (.call i _) := plan.trace.getLast? | throw "missing invocation in service trace"
  return i

/-- Recover typed replies without guessing a combination of ABI types. Usually the
    word hints already match the signatures. Otherwise probe one child at a time:
    a reverting reply terminates the DSL immediately after recording the request,
    so its signature is available even when the true reply enables further calls.
    At most n + 2 runs for n children. Only a fresh execution with actual replies
    supplies the accepted plan. The caller still compares effects via check. -/
def execute (p : Program) (target : DSL.Service.Target) (a : DSL.Ambient) (ctx : DSL.Context)
    (children : List Child) : Except String Plan := do
  let run := p.execute target a ctx
  let complete := fun rs => (run rs).filter fun plan => aligned children plan.trace
  if let some plan := complete (answers children) then return plan
  let mut known := []
  for c in children do
    let i ← nextInvocation run known c
    known := known ++ [decode c i]
  let some plan := complete known | throw "typed child replies do not complete service execution"
  return plan

private def call (owner : World.Address) (c : Child) (i : Invocation) (a : Answer) :
    Except String Unit := do
  if c.sender != owner || c.target.val != i.target then throw "child address differs"
  if !DSL.Ty.uint.fits i.amount then throw "payment out of range"
  if c.result == .refused || c.used > c.limit then throw "invalid entered child"
  let some message := ServiceRoute.message i | throw "invalid child arguments"
  if message.data != c.input then throw "child calldata differs"
  match i with
  | .send _ wei =>
    if c.kind != .call wei || c.limit != World.Execution.Send.grant wei then
      throw "payment or stipend differs"
    if a != decode c i then throw "payment answer differs"
  | .abi _ wei sig .. =>
    if sig.output == .string then throw "unsupported dynamic child output"
    let kind := if sig.mutability == .nonpayable then World.Kind.call wei else .staticCall
    if c.kind != kind || (kind == .staticCall && wei != 0) then throw "child mode or value differs"
    if a != decode c i then throw "typed child reply differs"

/-- Only a machine-certified interruption may use a prefix. Match each
    entered request against the continuation selected by earlier typed replies.
    A probe never supplies an answer to that continuation. No result, update or
    receipt event is taken from the interrupted source invocation. -/
def checkPrefix (p : Program) (target : DSL.Service.Target) (a : DSL.Ambient) (ctx : DSL.Context)
    (owner : World.Address) (children : List Child) : Except String Unit := do
  let mut known := []
  for c in children do
    let i ← nextInvocation (p.execute target a ctx) known c
    let actual := decode c i
    call owner c i actual
    known := known ++ [actual]

private def exit (p : Program) : DSL.Service.Return → Except String World.Exit
  | .success xs => do
    if !xs.all DSL.Ty.uint.fits then throw "return word out of range"
    return .returned (xs.flatMap (EVM.write 32))
  | .failure .empty => pure (.reverted [])
  | .failure .staticViolation => pure .exception
  | .failure (.typed name args) => do
    let [err] := p.declarations.errors.filter (·.name == name) | throw "unknown or ambiguous error"
    if (World.Wire.arguments err.inputs args).isNone then throw "invalid error arguments"
    return .reverted (Auto.payload err args)

/-- Events visible in this frame's own receipt. The enclosing replay is
    responsible for discarding a reverted ancestor's entire journal. -/
def emitted (p : Program) (owner : World.Address) (plan : Plan) :
    Except String (List EVM.Storage.Log) := do
  let mut journal := []
  for effect in plan.trace do
    if let .log name args := effect then
      let [ev] := p.declarations.events.filter (·.name == name) | throw "unknown or ambiguous event"
      if ev.indexed.length != ev.inputs.length || ev.indexed.count true > 3 ||
          (World.Wire.arguments ev.inputs args).isNone then throw "invalid event arguments"
      journal := Auto.encodeLog owner.val ⟨ev,args⟩ :: journal
  return match plan.result with
    | .success _ => journal.reverse
    | .failure _ => []

/-- Compare a plan from Program.execute to the actual delivery. Storage and
    ETH rollback are checked separately by the transaction replay. Inherited
    static mode precludes value transfer but leaves the CALL opcode unchanged. -/
def check (p : Program) (owner : World.Address) (children : List Child)
    (logs : List EVM.Storage.Log) (result : World.Exit) (plan : Plan)
    (static : Bool := false) : Except String Unit := do
  if result != (← exit p plan.result) then throw "service exit differs"
  if !static && plan.result == .failure .staticViolation then throw "unexpected static violation"
  if static && (!plan.updates.isEmpty || plan.trace.any (· matches .log ..)) then
    throw "write in static service"
  if logs != (← emitted p owner plan) then throw "service events differ"
  let mut pending := children
  for effect in plan.trace do
    if let .call i a := effect then
      let c :: rest := pending | throw "missing child"
      if static && i.amount != 0 then throw "payment in static service"
      call owner c i a
      pending := rest
  if !pending.isEmpty then throw "unexpected child"

end FormalEVM.IR.Auto.Batch.ServiceEffects
