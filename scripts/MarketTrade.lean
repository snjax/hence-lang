import FormalEVM.DSL.Exchange.Actions
import FormalEVM.DSL.Exchange.Route.Model
import FormalEVM.IR.Auto.Journal
import Lean.Data.Json

/- The same elaborator and continuation terms as the certificate. Only the
   factory lookup, guard predicates and price limits are lowered here. -/
open FormalEVM DSL Exchange Exchange.Full
open Lean (Json toJson fromJson?)

private def splitTrade (e : Service.Entry) :
    Except String (List Service.Action × Service.Body) := do
  let .finish actions result := e.body | throw s!"unsupported branch in {e.name}"
  let some i := actions.findIdx? (fun
      | .rule ⟨_, .call c⟩ _ => c.method != Liquidity.registry
      | _ => false)
    | throw s!"missing pricing call in {e.name}"
  return (actions.take i, .finish (actions.drop i) result)

-- A route may constrain both the computed price and the ETH quote. Split
-- only consecutive plain requires after the price has been checked, and
-- compare all other actions and return expressions to the original model.
private def splitLimits (price : Option Expr) (b : Service.Body) :
    Except String (Service.Body × List Service.Action) := do
  let some x := price | return (b, [])
  let .finish actions result := b | throw "expected straight-line settlement"
  let some i := actions.findIdx? (· == Liquidity.Term.check x) | throw "missing price check"
  let rest := actions.drop (i+1)
  let limits := rest.takeWhile fun
    | .rule ⟨[], .require _ none⟩ none => true
    | _ => false
  return (.finish (actions.take (i+1) ++ rest.drop limits.length) result, limits)

private def beforePrice (p : Service.Program) (spec : Service.Entry) (price : Option Expr) :
    Except String (List Service.Action × List Service.Action) := do
  let some e := p.method spec.name | throw s!"missing method {spec.name}"
  let (actions, body) ← splitTrade e
  let (settlement, limits) ← splitLimits price body
  unless e.inputs == spec.inputs && e.outputs == spec.outputs &&
      settlement == (← splitLimits price (← splitTrade spec).2).1 do
    throw s!"unsupported settlement in {e.name}"
  return (actions, limits)

private def guardOp (peer : Option Expr) (a : Service.Action) : Except String (Option (String × Nat)) :=
  match a with
  -- A bound argument and sender are total after ABI decoding. A check of
  -- an arbitrary arithmetic expression could still revert.
  | .rule ⟨[], .check (.arg _)⟩ none | .rule ⟨[], .check .sender⟩ none => pure none
  | .rule ⟨[], .check (.response 0)⟩ none =>
    if peer == some (.response 0) then pure none else throw "unexpected response"
  | .rule ⟨[], .require c none⟩ none => match c with
    | .ne x y => do
      let op ← match y with
        | .scalar "$self" => pure "notSelf"
        | .addr 0 => pure "nonzero"
        | _ => throw "unsupported address test"
      if some x == peer then return some ("peer." ++ op, 0)
      let .arg i := x | throw "unsupported address expression"
      return some (op, i)
    | .le (.scalar "$timestamp") (.arg i) => pure (some ("until", i))
    | .lt (.scalar "$timestamp") (.arg i) => pure (some ("after", i))
    | .lt (.lit 0) (.arg i) => pure (some ("positive", i))
    | .lt (.lit 0) (.scalar "$value") => pure (some ("value", 0))
    | _ => throw "unsupported trade condition"
  | _ => throw "unsupported action before pricing"

private def direct (p : Service.Program) (o : Trade.Order) (path : String) :
    Except String Json := do
  let spec := Trade.Build.entry o
  let guards ← (← beforePrice p spec none).1.filterMapM (guardOp none)
  return Json.mkObj [("name", toJson spec.name), ("path", toJson path),
    ("recipient", toJson (spec.inputs.findIdx? (· == .address))), ("guards", toJson guards)]

private def limitOp (price : Expr) (quote : Option Expr) (a : Service.Action) :
    Except String Json := do
  let .rule ⟨[], .require c none⟩ none := a | throw "unexpected price guard"
  let (bound, strict, v, i) ← match c with
    | .le (.arg i) v => pure ("min", false, v, i)
    | .lt (.arg i) v => pure ("min", true, v, i)
    | .le v (.arg i) => pure ("max", false, v, i)
    | .lt v (.arg i) => pure ("max", true, v, i)
    | _ => throw "unsupported price guard"
  let slot ← if v == price then pure 1 else if some v == quote then pure 2
    else throw "unsupported price expression"
  return Json.mkObj [("bound", toJson bound), ("strict", toJson strict),
    ("slot", toJson slot), ("argument", toJson i)]

private def routed (p : Service.Program) (o : Route.Order) : Except String Json := do
  let spec := Route.Build.entry o
  let i := Route.Build.count o
  let quote := if o.exact == .output then some (Expr.response i) else none
  let price := Route.Build.price o.exact (i + quote.toList.length) (quote.getD (.arg 0))
  let (actions, tests) ← beforePrice p spec (some price)
  let limits ← tests.mapM (limitOp price quote)
  let .arg last := Route.Build.last o | throw "missing market argument"
  let recipient := match Route.Build.destination o with | .arg i => some i | _ => none
  let lookup := Liquidity.Term.request (.scalar "factory") Liquidity.registry [.arg last]
  let index := actions.findIdx? (· == lookup)
  unless index.isSome == (o.market == .token) do throw s!"unexpected lookup in {spec.name}"
  -- The factory may observe the call. Never hoist a predicate across it.
  let (early, shared) ← match index with
    | some i => do
      let early ← (actions.take i).filterMapM (guardOp none)
      let shared ← (actions.drop (i+1)).filterMapM (guardOp (some (.response 0)))
      pure (early, shared)
    | none => do
      let tests ← actions.filterMapM (guardOp (some (.arg last)))
      pure (tests.partition (fun (op, _) => op == "notSelf" || op == "nonzero"))
  return Json.mkObj [("name", toJson spec.name),
    ("path", toJson (if o.exact == .input then "Input" else "Output")),
    ("recipient", toJson recipient), ("target", toJson last), ("lookup", toJson index.isSome),
    ("guards", toJson early), ("shared", toJson shared), ("limits", toJson limits)]

private def selector (s : Signature) : Json := toJson (EVM.methodID s.canonical)

private def plan (raw : List Nat) : Except String Json := do
  let p ← Service.parse raw imports
  unless p.receive == some (Trade.Build.entry .receive).body do
    throw "unsupported receive path"
  let mut paths := #[]
  for eth in [true, false] do
    for side in [Exact.input, Exact.output] do
      for to in [none, some 0] do
        let order := if eth then Trade.Order.ether side 0 0 to else .token side 0 0 0 to
        let path := (if eth then "eth" else "token") ++ (if side == .input then "Input" else "Output")
        paths := paths.push (← direct p order path)
  let mut routes := #[]
  for side in [Exact.input, Exact.output] do
    for to in [none, some 0] do
      for m in [Route.Market.token, Route.Market.exchange] do
        routes := routes.push (← routed p ⟨m,side,0,0,0,0,to,0⟩)
  let selectors := Json.mkObj [
    ("transfer", selector Liquidity.transfer), ("transferFrom", selector Liquidity.transferFrom),
    ("factory", selector Liquidity.registry), ("quote", selector Route.peerPrice),
    ("Input", selector (Route.swap .input)), ("Output", selector (Route.swap .output))]
  let events ← ["TokenPurchase", "EthPurchase", "AddLiquidity", "RemoveLiquidity"].mapM fun name => do
    let some e := p.events.find? (·.name == name) | throw s!"missing event {name}"
    unless e.inputs == [.address, .uint, .uint] do throw s!"unsupported event shape {name}"
    return (name, Json.mkObj [("tag", toJson (IR.Auto.eventTag e)), ("indexed", toJson e.indexed)])
  return Json.mkObj [("abi", toJson p.canonical), ("direct", toJson paths), ("events", Json.mkObj events),
    ("routes", toJson routes), ("selectors", selectors),
    ("payable", toJson ((p.methods.filter (·.payable)).map (·.name)))]

-- Load Lean once for a batch. Every source is parsed and checked independently.
def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let .ok sources := (Json.parse input >>= fromJson? : Except String (List String))
    | throw (IO.userError "expected an array of sources")
  for source in sources do
    match plan (source.toUTF8.data.toList.map UInt8.toNat) with
    | .ok data => IO.println data.compress
    | .error reason => IO.println (Json.str reason).compress
