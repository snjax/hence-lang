import FormalEVM.IR.Auto.Batch.LeafBudget
import FormalEVM.IR.Auto.Dynamic
import FormalEVM.DSL.Bounded
import FormalEVM.World.WireCall

/-! Finite replay of read-only ABI queries in a DSL method. Both arguments
and answers are recovered from the executed frames. No provider assertion
or external observations are supplied by the receipt. -/
namespace FormalEVM.IR.Auto.Batch.StaticQueries
open World

/-- Offsets are relative to the start of the tuple. Two strings may share
    a slice and neither alignment, padding nor a canonical tail is required.
    Check ranges in Nat before dropping any number of bytes from the input. -/
def values (a : DSL.Bounded.Action) (bs : Bytes) : Except String (List DSL.Bounded.Value) := do
  let head := 32 * a.params.length
  if bs.length < head then throw "short writer calldata"
  let mut pos := 0
  let mut vs := []
  for p in a.params do
    let word := EVM.read 32 (bs.drop pos)
    match p with
    | .scalar => vs := DSL.Bounded.Value.scalar word :: vs
    | .text n =>
      let some slice := Dynamic.locate bs word n
        | if word ≥ 2^64 || word + 32 > bs.length then throw "invalid writer offset"
          else if EVM.read 32 (bs.drop word) > n then throw "oversized writer string"
          else throw "truncated writer string"
      vs := .text (slice.bytes bs) :: vs
    pos := pos + 32
  return vs.reverse

/-- Only wire errors reject the request. An unsupported profile or a
    lowering failure is an error in the checker, even on a reverting trace. -/
def decode (a : DSL.Bounded.Action) (bs : Bytes) : Except String (Option (List Nat)) := do
  if a.params.any (fun p => match p with
      | .text n => n > 64
      | .scalar => false) then throw "unsupported writer capacity"
  let .ok vs := values a bs | return none
  let some args := a.args vs | throw "invalid writer arguments"
  return some args

def arguments (a : DSL.Bounded.Action) (bs : Bytes) : Except String (List Nat) := do
  let some args ← decode a bs | do
    let .error msg := values a bs | throw "unexpected writer rejection"
    throw msg
  return args

abbrev Children := List (Kind × FrameReplay.Node)

/-- Closed ABI reads may reach a different deployed provider, even the caller.
    Admit only a single failed static leaf with no effects. The provider's
    catalog must also establish a dispatch miss in LeafReplay. -/
def denied (parent : Frame) (cs : Children) : Bool := Id.run do
  let [(.staticCall,.frame j f r [] w)] := cs | return false
  return f.readOnly && f.sender == parent.owner && f.value == 0 && f.owner == f.codeAt &&
    !Calls.precompile f.owner && !(j.ledger.code f.owner).isEmpty &&
    r.observed.isEmpty && w.persistent.isEmpty && w.transient.isEmpty &&
    j.ledger.state.logs == r.pending.ledger.state.logs &&
    j.ledger.state.refund == r.pending.ledger.state.refund &&
    (r.exit == .reverted [] ||
      (r.exit == .exception && r.gasLeft == 0 && LeafBudget.check j f w))

/-- At a missing response, use the DSL rule itself to recover the expected
signature and destination. This respects guards and earlier answers. Each
static query must precede every DSL write or event, with no callbacks. -/
def execute (m : DSL.Method) (ctx : DSL.Context) (parent : Frame)
    (children : Children) : Except String DSL.Plan := do
  if !m.toSignature.accepts ctx.args then throw "invalid query arguments"
  let mut state : DSL.Frame := {}
  let mut rest := children
  let mut answers := []
  for rule in m.body do
    if let some next := state.step ctx rule then
      state := next
    else
      let .call i := rule.clause | throw "undefined query rule"
      if i.dependency != .abi || i.policy != .closed || i.method.mutability == .nonpayable ||
          i.method.output == .string then throw "unsupported query policy"
      if !state.updates.isEmpty || state.trace.any (fun e => match e with
          | .log .. => true | _ => false) then throw "query after local effects"
      let (.staticCall,.frame _ f out [] _) :: tail := rest | throw "expected isolated STATICCALL"
      let context := {ctx with responses := state.responses}
      if Wire.frame Wire.ethereum i context parent f.gas != some f ||
          (f.owner == parent.owner && !denied parent children) then
        throw "query frame differs"
      let answer := (Wire.decode i.method.output out.exit).reply
      let some next := DSL.Frame.step ctx {state with pending := [answer]} rule
        | throw "undefined query reply"
      state := next
      rest := tail
      answers := answer :: answers
  if !rest.isEmpty then throw "extra query frame"
  let some plan := m.execute ctx answers.reverse | throw "undefined query plan"
  return plan

end FormalEVM.IR.Auto.Batch.StaticQueries
