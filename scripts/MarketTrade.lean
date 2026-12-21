import Hence.DSL.Exchange.Sources
import Hence.DSL.Exchange.Full
import Hence.IR.Auto.ServiceEquiv
import Hence.DSL.Exchange.Route.Model
import Hence.DSL.Service.Conjunction
import Hence.IR.Auto.MarketSurface
import Lean.Data.Json

/- The same elaborator and continuation terms as the certificate. Only the
   selected predicates and expressions are lowered here. -/
open Hence DSL Exchange Exchange.Full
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

-- Public names and declaration positions are independent of trade roles.
-- Match the entire settlement after extracting only the supported guards.
-- This distinguishes a peer from a registry result even for identical ABIs.
private def tradeRole (p : Service.Program) (spec : Service.Entry) (price : Option Expr) :
    Except String (String × List Service.Action × List Service.Action) := do
  let (expected, _) ← splitLimits price (← splitTrade spec).2
  let matchesRole := p.methods.filterMap fun e => do
    guard (e.inputs == spec.inputs && e.outputs == spec.outputs)
    let (actions, body) ← (splitTrade e).toOption
    let (settlement, limits) ← (splitLimits price body).toOption
    guard (Service.Conjunction.agrees (some settlement) expected)
    return (e.name, actions, limits)
  match matchesRole with
  | [] => throw s!"unsupported settlement in {spec.name}"
  | [one] => pure one
  | _ =>
    let kind := if price.isSome then "routed" else "direct"
    throw s!"ambiguous {kind} role {spec.name}"

-- The liquidity entry certificate covers only this smaller guard vocabulary.
private def simpleGuard (peer : Option Expr) (a : Service.Action) : Except String (Option (String × Nat)) :=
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

-- A bound is confined to one pure phase. In particular a check after a
-- registry call cannot become an ABI header check, even if it reads only
-- calldata. Keep the original endpoints for the generated witness.
private inductive Test where
  | simple (name : String) (i : Nat)
  | bound (index : Option Nat) (lower strict : Bool) (amount : Nat)

private instance : Lean.ToJson Test where
  toJson
    | .simple op i => toJson (op,i)
    | .bound i lower strict n => .arr #[.str "bound", toJson i, toJson lower, toJson strict, toJson n]

private def guardOp (peer : Option Expr) (a : Service.Action) : Except String (Option Test) := do
  let bound (x : Expr) (lower strict : Bool) (n : Nat) := do
    let i ← match x with
      | .arg j => pure (some j)
      | .scalar "$value" => pure none
      | _ => throw "unsupported trade condition"
    unless n < 2^256 do throw "guard literal exceeds uint256"
    return some (Test.bound i lower strict n)
  match simpleGuard peer a with
  | .ok g => return g.map fun (op,i) => .simple op i
  | .error original =>
    let .rule ⟨[], .require c none⟩ none := a | throw original
    match c with
    | .lt (.lit n) x => bound x true true n
    | .le (.lit n) x => bound x true false n
    | .lt x (.lit n) => bound x false true n
    | .le x (.lit n) => bound x false false n
    | _ => throw original

-- Only a proposal. Each route independently proves positivity in Lean
-- from the complete conjunction, including both sides of any registry call.
private def priceGuard (name : String) (value : Bool) (guards : List Test) :
    Except String Unit := do
  let positive := guards.any fun
    | .simple op i => op == (if value then "value" else "positive") && i == 0
    | .bound i lower strict n => i == (if value then none else some 0) &&
        lower && (strict || n > 0)
  unless positive do throw s!"missing positive price amount in {name}"

private def direct (p : Service.Program) (o : Trade.Order) (path : String) :
    Except String Json := do
  let spec := Trade.Build.entry o
  -- Compare the entire suffix, including the direction of the inequality
  -- and the position of the refund. Reject an ambiguous implementation.
  let loose := tradeRole p spec none
  let tight := tradeRole p (Trade.Build.entry o true) none
  let (strict, name, actions) ← match loose, tight with
    | .ok (n, a, _), .error _ => pure (false, n, a)
    | .error _, .ok (n, a, _) => pure (true, n, a)
    | .error msg, .error _ => throw msg
    | _, _ => throw s!"ambiguous price guard in {spec.name}"
  let guards ← actions.filterMapM (guardOp none)
  let fromValue := match o with
    | .ether .input _ _ _ | .receive => true
    | _ => false
  priceGuard name fromValue guards
  return Json.mkObj [("name", toJson name), ("path", toJson path), ("strict", toJson strict),
    ("recipient", toJson (spec.inputs.findIdx? (· == .address))), ("guards", toJson guards)]

private def limitOp (price : Expr) (quote : Option Expr) (a : Service.Action) :
    Except String Json := do
  let .rule ⟨[], .require c none⟩ none := a | throw "unexpected price guard"
  let (x, y, strict) ← match c with
    | .le x y => pure (x, y, false)
    | .lt x y => pure (x, y, true)
    | _ => throw "unsupported price guard"
  let (bound, v, i, extra) ← match x, y with
    | .arg i, v => pure ("min", v, i, [])
    | v, .arg i => pure ("max", v, i, [])
    | .lit n, v | v, .lit n => do
      unless n < 2^256 do throw "price literal exceeds uint256"
      pure (if x == .lit n then "min" else "max", v, 0, [("literal", toJson n)])
    | _, _ => throw "unsupported price guard"
  let slot ← if v == price then pure 1 else if some v == quote then pure 2
    else throw "unsupported price expression"
  return Json.mkObj ([("bound", toJson bound), ("strict", toJson strict),
    ("slot", toJson slot), ("argument", toJson i)] ++ extra)

private def routed (p : Service.Program) (o : Route.Order) : Except String Json := do
  let spec := Route.Build.entry o
  let i := Route.Build.count o
  let quote := if o.exact == .output then some (Expr.response i) else none
  let price := Route.Build.price o.exact (i + quote.toList.length) (quote.getD (.arg 0))
  let (name, actions, tests) ← tradeRole p spec (some price)
  let limits ← tests.mapM (limitOp price quote)
  let .arg last := Route.Build.last o | throw "missing market argument"
  let recipient := match Route.Build.destination o with | .arg i => some i | _ => none
  let lookup := Liquidity.Term.request (.scalar "factory") Liquidity.registry [.arg last]
  let index := actions.findIdx? (· == lookup)
  unless index.isSome == (o.market == .token) do throw s!"unexpected lookup in {name}"
  -- The factory may observe the call. Never hoist a predicate across it.
  let (early, shared) ← match index with
    | some i => do
      let early ← (actions.take i).filterMapM (guardOp none)
      let shared ← (actions.drop (i+1)).filterMapM (guardOp (some (.response 0)))
      pure (early, shared)
    | none => do
      let tests ← actions.filterMapM (guardOp (some (.arg last)))
      pure (tests.partition fun
        | .simple op _ => op == "notSelf" || op == "nonzero"
        | .bound .. => false)
  if o.exact == .input then priceGuard name false (early ++ shared)
  return Json.mkObj [("name", toJson name),
    ("path", toJson (if o.exact == .input then "Input" else "Output")),
    ("recipient", toJson recipient), ("target", toJson last), ("lookup", toJson index.isSome),
    ("guards", toJson early), ("shared", toJson shared), ("limits", toJson limits)]

namespace LPPlan
open Liquidity.Term Expr
open Service (Body Entry)

-- A payable trade can also take three uints and return one uint. Only
-- issuance has a supply branch. Validate both branches and the entire
-- redemption below before returning any plan to the emitter.
private def entryOf (p : Service.Program) (spec : Entry) : Except String Entry := do
  let candidates := p.methods.filter fun e =>
    e.inputs == spec.inputs && e.outputs == spec.outputs && e.payable == spec.payable &&
      match e.body, spec.body with
      | .branch .., .branch .. | .finish .., .finish .. => true
      | _, _ => false
  match candidates with
  | [] => throw s!"unsupported liquidity ABI in {spec.name}"
  | [e] => pure e
  | _ => throw s!"ambiguous liquidity role {spec.name}"

-- Infer a candidate from the pure prefix only. Comparing the whole body
-- with that candidate rejects missing or conflicting demands as well as
-- predicates moved across a typed failure, write or external call.
private def initialFloor (b : Body) : Except String Floor := do
  let .finish actions _ := b | throw "missing seed settlement"
  let candidate : Option Floor := (actions.takeWhile Service.Conjunction.plain).findSome? fun
    | .rule ⟨[],.require (.le (.lit n) (.scalar "$value")) none⟩ none => some ⟨false,n⟩
    | .rule ⟨[],.require (.lt (.lit n) (.scalar "$value")) none⟩ none => some ⟨true,n⟩
    | _ => none
  let some floor := candidate | throw "missing initial deposit minimum"
  unless Service.Conjunction.agrees (some b) (freshWith floor) do
    throw "unsupported seed settlement"
  unless floor.minimum < 2^256 do throw "initial deposit minimum exceeds word"
  return floor

private def factor (x : Expr) : Except String String :=
  if x == response 0 then pure "reserve"
  else if x == shares then pure "shares"
  else if x == cash then pure "cash"
  else throw "unsupported liquidity factor"

-- Match [n*x/d + bonus, n*y/d] and the guards required by Proportion.
-- The same result expressions must feed the legacy updates, calls and logs.
private def proportional (name : String) (issue : Bool) (b : Body) : Except String Json := do
  let .finish actions result := b | throw "unsupported liquidity branch"
  let some i := actions.findIdx? (· == readReserve) | throw "missing reserve query"
  let last := if issue then Liquidity.Term.check (cash.sub value) else demand ((lit 0).lt shares)
  let before := actions.take i
  unless before.contains last do throw "missing liquidity denominator check"
  let guards ← (before.filter (· != last)).filterMapM (simpleGuard none)
  unless issue || guards.contains ("positive", 0) do throw "missing positive redemption amount"
  -- Infer the operands from their observable uses. The programmer can
  -- introduce the two local expressions in either order.
  let rest := actions.drop (i+1)
  let checks := rest.takeWhile Service.Conjunction.plain
  let effects := rest.dropWhile Service.Conjunction.plain
  let (first, second) ← if issue then do
      let some deposited := (effects.findSome? fun
        | .rule ⟨[],.call c⟩ none => c.args[2]?
        | _ => none)
        | throw "missing liquidity deposit"
      let [minted] := result | throw "unsupported liquidity settlement"
      pure (deposited, minted)
    else do
      let [eth,tokenAmount] := result | throw "unsupported liquidity settlement"
      pure (eth,tokenAmount)
  let calculations := [Liquidity.Term.check first, Liquidity.Term.check second]
  unless calculations.all checks.contains do throw "missing liquidity arithmetic"
  let (q, bonus) := match first with
    | .add q (.lit n) => (q, n)
    | _ => (first, 0)
  let .div (.mul n x) d := q | throw "unsupported first liquidity proportion"
  let .div (.mul m y) f := second | throw "unsupported second liquidity proportion"
  unless n == m && d == f && n == (if issue then value else arg 0) &&
      d == (if issue then cash.sub value else shares) && bonus < 2^256 do
    throw "incompatible liquidity proportions"
  let products := [fits (n.mul x), fits (n.mul y)]
  unless products.all checks.contains do throw "missing liquidity product bounds"
  let required := if issue then [fits (shares.add second)]
    else [Liquidity.Term.check sender, demand ((arg 0).le units)]
  let settlement := if issue then mintPair first second else burnPair first second
  unless required.all checks.contains && Service.Conjunction.sameBlock effects settlement do
    throw "unsupported liquidity settlement"
  let fixed := calculations ++ products ++ required
  let tests := (checks.filter fun a => !fixed.contains a).eraseDups
  let limits ← tests.mapM (limitOp first (some second))
  return Json.mkObj [("name", toJson name), ("guards", toJson guards),
    ("limits", toJson limits), ("bonus", toJson bonus),
    ("x", toJson (← factor x)), ("y", toJson (← factor y))]

def extract (p : Service.Program) : Except String Json := do
  let issue ← entryOf p issuance
  let burn ← entryOf p redemption
  let .branch actions test yes no := issue.body | throw "missing supply branch"
  unless test == (lit 0).lt shares do throw "unsupported supply test"
  let common ← actions.filterMapM (simpleGuard none)
  unless common.contains ("value", 0) do throw "missing positive deposit"
  let floor ← initialFloor no
  return Json.mkObj [("common", toJson common), ("minimum", toJson floor.minimum),
    ("floor", toJson (floor.strict, floor.amount)),
    ("issue", ← proportional issue.name true yes), ("burn", ← proportional burn.name false burn.body)]

end LPPlan

open IR.Auto.MarketSurface

private def selector (s : Signature) : Export Json := do
  return toJson (← methodID s.canonical)

private def bytes (s : String) := s.toUTF8.data.toList.map UInt8.toNat

private def program : Json → Except String (Service.Program × Option String)
  | .str actions => do return (← Service.parse (bytes actions) imports, none)
  | .arr #[.str "model", .str lp, .str exchange, .str actions] => do
    let deps := dependencies (bytes lp) (bytes exchange)
    unless Service.Equivalence.accepts (bytes actions) deps DSL.Exchange.Full.program do
      throw "Different Exchange model"
    return (DSL.Exchange.Full.program, none)
  | .arr #[.str lp, .str exchange, .str actions] =>
    planSources (bytes lp) (bytes exchange) (bytes actions)
  | _ => .error "expected an action source or three market sources"

private def plan (source : Json) : Export Json := do
  let (p, replaySource) ← program source
  let receiveStrict := Service.Conjunction.agrees p.receive (Trade.Build.entry .receive true).body
  unless receiveStrict || Service.Conjunction.agrees p.receive (Trade.Build.entry .receive).body do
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
    ("transfer", ← selector Liquidity.transfer), ("transferFrom", ← selector Liquidity.transferFrom),
    ("factory", ← selector Liquidity.registry), ("quote", ← selector Route.peerPrice),
    ("Input", ← selector (Route.swap .input)), ("Output", ← selector (Route.swap .output))]
  let events ← ["TokenPurchase", "EthPurchase", "AddLiquidity", "RemoveLiquidity"].mapM fun name => do
    let some e := p.events.find? (·.name == name) | throw s!"missing event {name}"
    unless e.inputs == [.address, .uint, .uint] do throw s!"unsupported event shape {name}"
    let tag ← digest (Signature.mk e.name e.inputs .unit .pure).canonical
    return (name, Json.mkObj [("tag", toJson tag), ("indexed", toJson e.indexed)])
  let extra := replaySource.toList.map fun raw => ("replaySource", toJson raw)
  return Json.mkObj (extra ++ [("surface", ← serviceM p),
    ("swapFee", Json.mkObj [("net", toJson swapNet), ("scale", toJson swapScale)]),
    ("direct", toJson paths), ("receiveStrict", toJson receiveStrict), ("events", Json.mkObj events),
    ("routes", toJson routes), ("selectors", selectors), ("liquidity", ← LPPlan.extract p),
    ("payable", toJson ((p.methods.filter (·.payable)).map (·.name)))])

-- Load Lean once for a batch. Every source is parsed and checked independently.
def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let .ok (.arr sources) := Json.parse input
    | throw (IO.userError "expected an array of sources")
  let mut cache := {}
  for source in sources do
    match (plan source).run cache with
    | .ok (data, next) =>
      cache := next
      IO.println data.compress
    | .error reason => IO.println (Json.str reason).compress
