import FormalEVM.DSL.ThreePool.Contract
import FormalEVM.DSL.Fixed.Trace

open Lean FormalEVM.DSL.Fixed FormalEVM.DSL.ThreePool

structure ExternalCall where
  target : Nat
  signature : String
  args : List Nat
  static : Bool
  output : List Nat
  deriving FromJson

structure Entry where
  label : String
  signature : String
  args : List Nat
  timestamp : Nat
  success : Bool
  reason : String
  output : List Nat
  calls : List ExternalCall
  logs : List (String × List Nat)
  reserves : List Nat
  deriving FromJson

structure Run where
  sender : Nat
  pool : Nat
  initialTime : Nat
  arguments : List Nat
  entries : List Entry
  deriving FromJson

def transcript (calls : List ExternalCall) : Except String Transcript := do
  let tokens := [Assets.balanceOf, Assets.totalSupply, Assets.transfer, Assets.transferFrom,
    Assets.issue, Assets.redeem]
  calls.mapM fun c => do
    let some d := tokens.find? (·.canonical == c.signature)
      | throw s!"unknown child {c.signature}"
    unless d.view == c.static && d.accepts c.args do throw "wrong token invocation"
    return (⟨c.target,d,c.args⟩,.returned c.output)

def step (r : Run) (s : Pool) (e : Entry) : Except String Pool := do
  let some d := methods.find? (·.header.canonical == e.signature)
    | throw s!"unknown method {e.signature}"
  let calls ← transcript e.calls
  let frame : Context := ⟨r.sender,r.pool,e.timestamp⟩
  let some result := d.run s frame e.args false false calls
    | throw "external call mismatch"
  let t ← match result with
    | .staticViolation => throw "static violation"
    | .revert reason => do
      unless !e.success && e.logs.isEmpty && reason.getD "" == e.reason do
        throw s!"unexpected revert {repr reason}"
      pure s
    | .success a => do
      unless e.success && a.values == e.output do throw s!"unexpected result {a.values}"
      let events := a.logs.map fun l => (l.event.canonical,l.values)
      unless a.logs.all (·.valid Events.all) && events == e.logs do
        throw s!"unexpected events {repr events}"
      pure a.state
  unless words t.balances == e.reserves do throw s!"unexpected reserves {repr t.balances}"
  return t

def main : IO Unit := do
  let json ← IO.ofExcept (Json.parse (← (← IO.getStdin).readToEnd))
  let r : Run ← IO.ofExcept (fromJson? json)
  let .done initial := init.init ⟨r.sender,r.pool,r.initialTime⟩ r.arguments
    | throw (IO.userError "invalid constructor arguments")
  let mut state := initial
  for e in r.entries do
    match step r state e with
    | .error why => throw (IO.userError s!"{e.label}: {why}")
    | .ok next => state := next
  IO.println s!"ThreePool DSL matched {r.entries.length} operations, final owner {state.owner}"
