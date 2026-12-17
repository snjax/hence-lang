import FormalEVM.IR.Auto.Batch.FrameReplay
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
def arguments (a : DSL.Bounded.Action) (bs : Bytes) : Except String (List Nat) := do
  let head := 32 * a.params.length
  if bs.length < head then throw "short writer calldata"
  let mut pos := 0
  let mut vs := []
  for p in a.params do
    let word := EVM.read 32 (bs.drop pos)
    match p with
    | .scalar => vs := DSL.Bounded.Value.scalar word :: vs
    | .text n =>
      if n > 64 then throw "unsupported writer capacity"
      if word ≥ 2^64 || word + 32 > bs.length then throw "invalid writer offset"
      let slice := bs.drop word
      let len := EVM.read 32 slice
      if len > n then throw "oversized writer string"
      if word + 32 + len > bs.length then throw "truncated writer string"
      vs := .text ((slice.drop 32).take len) :: vs
    pos := pos + 32
  let some args := a.args vs.reverse | throw "invalid writer arguments"
  return args

abbrev Children := List (Kind × FrameReplay.Node)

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
      if Wire.frame Wire.ethereum i context parent f.gas != some f || f.owner == parent.owner then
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
