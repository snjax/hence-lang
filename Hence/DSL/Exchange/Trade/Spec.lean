import Hence.DSL.Exchange.Liquidity.Spec
import Hence.DSL.Exchange.Price

namespace Hence.DSL.Exchange.Full.Trade
open Service (Answer Target)
open Liquidity (Trace Verdict ask stop send transferFrom transfer)

/-- An omitted recipient is the Swap variant. Empty calldata has its own
    recipient, deadline, slippage limit and return convention. -/
inductive Order where
  | ether (exact : Exact) (tokens deadline : Nat) (recipient : Option Nat)
  | token (exact : Exact) (amount limit deadline : Nat) (recipient : Option Nat)
  | receive
  deriving Repr, DecidableEq

def Order.target : Order → Target
  | .ether e _ _ to => .named ("ethToToken" ++ (if to.isSome then "Transfer" else "Swap") ++
      (if e == .input then "Input" else "Output"))
  | .token e _ _ _ to => .named ("tokenToEth" ++ (if to.isSome then "Transfer" else "Swap") ++
      (if e == .input then "Input" else "Output"))
  | .receive => .empty

def Order.args : Order → List Nat
  | .ether _ n d to => n::d::to.toList
  | .token _ n m d to => n::m::d::to.toList
  | .receive => []

def Order.Valid : Order → Prop
  | .ether _ n d to => n < 2^256 ∧ d < 2^256 ∧ ∀ t ∈ to, t < 2^160
  | .token _ n m d to => n < 2^256 ∧ m < 2^256 ∧ d < 2^256 ∧ ∀ t ∈ to, t < 2^160
  | .receive => True

def Order.payable : Order → Bool
  | .token .. => false
  | _ => true

/-- Amount and limit are measured in sold and bought units for exact input.
    For exact output they are measured in bought and sold units. -/
structure Trade where
  direction : Direction
  exact : Exact
  amount : Nat
  limit : Nat
  recipient : Nat
  silent : Bool := false
  deriving Repr, DecidableEq

def Order.trade (a : Ambient) (caller : Nat) : Order → Trade
  | .ether .input n _ to => ⟨.ethToToken,.input,a.value,n,to.getD caller,false⟩
  | .ether .output n _ to => ⟨.ethToToken,.output,n,a.value,to.getD caller,false⟩
  | .token e n limit _ to => ⟨.tokenToEth,e,n,limit,to.getD caller,false⟩
  | .receive => ⟨.ethToToken,.input,a.value,1,caller,true⟩

def recipient (a : Ambient) : Option Nat → Bool
  | none => true
  | some r => decide (r ≠ a.self ∧ r ≠ 0)

def Order.active (a : Ambient) : Order → Bool
  | .ether _ n d to => recipient a to && decide (a.timestamp ≤ d ∧ 0 < n ∧ 0 < a.value)
  | .token e n m d to => recipient a to &&
      decide (a.value = 0 ∧ a.timestamp ≤ d ∧ 0 < n ∧ (e = .output ∨ 0 < m))
  | .receive => decide (0 < a.value)

def accept (s : State) (static : Bool) (rs : List Answer) (tr : Trace)
    (name : String) (caller sold bought : Nat) (result : List Nat) : Verdict :=
  if static then stop s rs tr .staticViolation
  else if rs.isEmpty then
    some (⟨.success result,tr ++ [.log name [caller,sold,bought]]⟩,s)
  else none

def pay (s : State) (static : Bool) (rs : List Answer) (tr : Trace)
    (to wei : Nat) (k : List Answer → Trace → Verdict) : Verdict :=
  if static && wei != 0 then stop s rs tr .staticViolation
  else send s rs tr to wei k

def sellETH (s : State) (static : Bool) (caller to sold bought : Nat)
    (result : List Nat) (rs : List Answer) (tr : Trace) : Verdict :=
  ask s rs tr (token s) transfer [to,bought] fun ok rest calls =>
    if ok = 1 then accept s static rest calls "TokenPurchase" caller sold bought result
    else stop s rest calls

def sellToken (a : Ambient) (s : State) (static : Bool) (caller to sold bought result : Nat)
    (rs : List Answer) (tr : Trace) : Verdict :=
  pay s static rs tr to bought fun after sent =>
    ask s after sent (token s) transferFrom [caller,a.self,sold] fun ok rest calls =>
      if ok = 1 then accept s static rest calls "EthPurchase" caller sold bought [result]
      else stop s rest calls

def settle (a : Ambient) (s : State) (caller : Nat) (trade : Trade)
    (static : Bool) (rs : List Answer) (tr : Trace) (result : Nat) : Verdict :=
  let to := trade.recipient
  let n := trade.amount
  let limit := trade.limit
  match trade.direction,trade.exact with
  | .ethToToken,.input =>
    if limit ≤ result then
      sellETH s static caller to n result (if trade.silent then [] else [result]) rs tr
    else stop s rs tr
  | .ethToToken,.output =>
    if result ≤ limit then
      if 0 < limit-result then
        pay s static rs tr caller (limit-result) (sellETH s static caller to result n [result])
      else sellETH s static caller to result n [result] rs tr
    else stop s rs tr
  | .tokenToEth,.input =>
    if limit ≤ result then sellToken a s static caller to n result result rs tr
    else stop s rs tr
  | .tokenToEth,.output =>
    if result ≤ limit then sellToken a s static caller to result n result rs tr
    else stop s rs tr

def priceThen (s : State) (rs : List Answer) (tr : Trace) (k : Nat → Verdict) :
    Result → Verdict
  | .success p => k p
  | .failure _ => stop s rs tr

/-- A strict price bound rejects the same trades and also rejects equality.
    The refund path checks this before any transfer. -/
def settleAt (a : Ambient) (s : State) (caller : Nat) (trade : Trade) (static : Bool)
    (rs : List Answer) (tr : Trace) (strict : Bool) (result : Nat) : Verdict :=
  if strict && result == trade.limit then stop s rs tr
  else settle a s caller trade static rs tr result

def priced (a : Ambient) (s : State) (caller : Nat) (trade : Trade) (static : Bool)
    (rs : List Answer) (tr : Trace) (r : Result) (strict : Bool := false) : Verdict :=
  match r with
  | .success p => settleAt a s caller trade static rs tr strict p
  | .failure _ => stop s rs tr

/-- Infer a candidate comparison from the one-token minimum on empty calldata.
    This is independent of the fee operands in the price expression. The complete
    source check and Build.mapped also require both named buyers to agree. -/
def payoutStrict? (p : Service.Program) : Option Bool := do
  let some (.finish actions _) := p.receive | none
  actions.findSome? fun
    | .rule ⟨[],.require (.le (.lit 1) _) none⟩ none => some false
    | .rule ⟨[],.require (.lt (.lit 1) _) none⟩ none => some true
    | _ => none

def payoutStrict : Bool := by_elab
  let some strict := payoutStrict? program | throwError "missing ETH input payout bound"
  return Lean.toExpr strict

/-- A candidate is a comparison of the second ABI argument with the
    quoted return expression. Ignore unrelated positivity checks. Both
    recipients have to agree. Build.mapped checks every action afterward. -/
def saleStrict? (p : Service.Program) (e : Exact) : Option Bool := do
  let read (recipient : Option Nat) : Option Bool := do
    let .named name := (Order.token e 0 0 0 recipient).target | none
    let method ← p.methods.find? (·.name == name)
    let .finish actions [price] := method.body | none
    let (lo, hi) := if e == .input then (Expr.arg 1, price) else (price, Expr.arg 1)
    match actions.filterMap (fun
      | .rule ⟨[],.require test none⟩ none =>
        if test == lo.le hi then some false else if test == lo.lt hi then some true else none
      | _ => none) with
    | [strict] => some strict
    | _ => none
  let strict ← read none
  guard ((← read (some 0)) == strict)
  return strict

private def sales : Bool × Bool := by_elab
  let some low := saleStrict? program .input | throwError "missing token input bound"
  let some high := saleStrict? program .output | throwError "missing token output bound"
  return Lean.toExpr (low, high)

def saleStrict : Exact → Bool
  | .input => sales.1
  | .output => sales.2

def Order.strict : Order → Bool
  | .ether .input .. | .receive => payoutStrict
  | .token e .. => saleStrict e
  | .ether .output .. => false

def quote (a : Ambient) (s : State) (caller : Nat) (order : Order)
    (static : Bool) (rs : List Answer) : Verdict :=
  if order.active a then
    let trade := order.trade a caller
    ask s rs [] (token s) balanceOf [a.self] fun reserve rest tr =>
      priced a s caller trade static rest tr
        (ordered trade.direction trade.exact (a.balance-a.value) reserve trade.amount) order.strict
  else stop s rs

end Hence.DSL.Exchange.Full.Trade
