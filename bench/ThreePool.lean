import FormalEVM.DSL.ThreePool.Contract
import FormalEVM.DSL.ThreePool.Composition

open FormalEVM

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
  childLogs : List (Nat × String × List Nat)
  wallet : List Nat
  inPool : List Nat
  lpBalance : Nat
  lpSupply : Nat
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

def setup (r : Run) (p : Pool) : Tokens.Ledger :=
  let lp := (DSL.CurveLP.bootResult r.sender "Curve.fi DAI/USDC/USDT".toUTF8.toList
    "3Crv".toUTF8.toList 18 0).2
  let base := Tokens.put (fun _ => none) p.token (DSL.CurveLP.assignResult lp r.sender r.pool false).2
  let coin := fun (l : Tokens.Ledger) (addr : Nat) (name : String) (places : Nat) =>
    let title := name.toUTF8.toList
    let c := (DSL.CurveLP.bootResult r.sender title title places 10000000).2
    Tokens.put l addr (DSL.CurveLP.approveResult c r.sender r.pool (2^256-1) false).2
  let dai := coin base p.coins.x "DAI" 18
  let usdc := coin dai p.coins.y "USDC" 6
  coin usdc p.coins.z "USDT" 6

def step (r : Run) (s : Pool) (ledger : Tokens.Ledger) (e : Entry) :
    Except String (Pool × Tokens.Ledger) := do
  let some d := methods.find? (·.header.canonical == e.signature)
    | throw s!"unknown method {e.signature}"
  let calls ← transcript e.calls
  let some (pending,logs) := Tokens.check r.pool ledger calls
    | throw "token state or reply mismatch"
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
  let committed := if e.success then pending else ledger
  unless (if e.success then logs else []) == e.childLogs do throw "token event mismatch"
  let some lp := committed t.token | throw "unknown LP"
  unless DSL.LP.supply lp == e.lpSupply && DSL.LP.balance lp r.sender == e.lpBalance do
    throw "inconsistent LP state"
  let assets ← (words t.coins).mapM fun addr => do
    let some a := committed addr | throw "unknown coin"
    return a
  unless assets.map (DSL.LP.balance · r.sender) == e.wallet &&
    assets.map (DSL.LP.balance · r.pool) == e.inPool do throw "inconsistent coin balances"
  return (t,committed)

def main : IO Unit := do
  let json ← IO.ofExcept (Json.parse (← (← IO.getStdin).readToEnd))
  let r : Run ← IO.ofExcept (fromJson? json)
  let .done initial := init.init ⟨r.sender,r.pool,r.initialTime⟩ r.arguments
    | throw (IO.userError "invalid constructor arguments")
  let ledger := setup r initial
  let some first := r.entries.head? | throw (IO.userError "no observations")
  let c :: cs := first.calls | throw (IO.userError "missing initial token calls")
  let probes : List Entry := [
    {first with calls := cs},
    {first with calls := c :: first.calls},
    {first with calls := cs ++ [c]},
    {first with calls := {c with output := [1]} :: cs},
    {first with calls := {c with target := initial.coins.x} :: cs},
    {first with calls := {c with static := !c.static} :: cs},
    {first with logs := []}, {first with childLogs := []},
    {first with reserves := []}, {first with lpSupply := first.lpSupply + 1},
    {first with success := false}]
  for probe in probes do
    if let .ok _ := step r initial ledger probe then
      throw (IO.userError "corrupted evidence was accepted")
  IO.println s!"Rejected {probes.length} corrupt transcripts"
  let mut state := (initial,ledger)
  for e in r.entries do
    match step r state.1 state.2 e with
    | .error why => throw (IO.userError s!"{e.label}: {why}")
    | .ok next => state := next
  IO.println s!"ThreePool DSL matched {r.entries.length} operations, final owner {state.1.owner}"
