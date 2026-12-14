import FormalEVM.DSL.Exchange.Trade.Price

namespace FormalEVM.DSL.Exchange.Full.Route
open Service (Answer Target)
open Liquidity (Trace Verdict ask stop transferFrom registry)

/-- The last address is interpreted as either a token resolved through the
    factory or a peer exchange supplied directly by the caller. -/
inductive Market where
  | token | exchange
  deriving Repr, DecidableEq

structure Order where
  market : Market
  exact : Exact
  amount : Nat
  limit : Nat
  etherLimit : Nat
  deadline : Nat
  recipient : Option Nat
  address : Nat
  deriving Repr, DecidableEq

structure Order.Valid (d : Order) : Prop where
  amount : d.amount < 2^256
  limit : d.limit < 2^256
  ether : d.etherLimit < 2^256
  deadline : d.deadline < 2^256
  recipient : ∀ r ∈ d.recipient, r < 2^160
  address : d.address < 2^160

def Order.name (d : Order) : String :=
  (if d.market == .token then "tokenToToken" else "tokenToExchange") ++
    (if d.recipient.isSome then "Transfer" else "Swap") ++
    (if d.exact == .input then "Input" else "Output")

def Order.args (d : Order) : List Nat :=
  d.amount :: d.limit :: d.etherLimit :: d.deadline :: (d.recipient.toList ++ [d.address])

def Order.admissible (d : Order) (a : Ambient) (peer : Nat) : Prop :=
  a.timestamp ≤ d.deadline ∧ 0 < d.amount ∧ (d.exact = .output ∨ 0 < d.limit) ∧
    0 < d.etherLimit ∧ peer ≠ a.self ∧ peer ≠ 0

instance (d : Order) (a : Ambient) (p : Nat) : Decidable (d.admissible a p) := by
  unfold Order.admissible
  infer_instance

def peerPrice : Signature := ⟨"getEthToTokenOutputPrice",[.uint],.uint,.view⟩

def swap (e : Exact) : Signature :=
  ⟨if e == .input then "ethToTokenTransferInput" else "ethToTokenTransferOutput",
    [.uint,.uint,.address],.uint,.nonpayable⟩

def payABI (s : State) (static : Bool) (rs : List Answer) (tr : Trace)
    (peer eth : Nat) (sig : Signature) (args : List Nat)
    (k : Nat → List Answer → Trace → Verdict) : Verdict :=
  if static && eth != 0 then stop s rs tr .staticViolation
  else match rs with
  | .abi r :: rest =>
    let calls := tr ++ [.call (.abi peer eth sig args .abi .closed) (.abi r)]
    match r with
    | .returned n => if sig.output.fits n then k n rest calls else stop s rest calls
    | _ => stop s rest calls
  | _ => none

def forward (a : Ambient) (s : State) (caller peer : Nat) (e : Exact) (sold eth tokens
    deadline recipient : Nat) (static : Bool) (rs : List Answer) (tr : Trace) : Verdict :=
  ask s rs tr (token s) transferFrom [caller,a.self,sold] fun ok rest calls =>
    if ok = 1 then
      payABI s static rest calls peer eth (swap e) [tokens,deadline,recipient] fun n rem steps =>
        Trade.accept s static rem steps "EthPurchase" caller sold eth
          [if e == .input then n else sold]
    else stop s rest calls

def settle (a : Ambient) (s : State) (caller peer : Nat) (d : Order)
    (static : Bool) (rs : List Answer) (tr : Trace) (n p : Nat) : Verdict :=
  let paid := fun sold eth tokens => forward a s caller peer d.exact sold eth tokens d.deadline
    (d.recipient.getD caller) static rs tr
  match d.exact with
  | .input =>
    if d.etherLimit ≤ p then paid n p d.limit else stop s rs tr
  | .output =>
    if p ≤ d.limit then
      if n ≤ d.etherLimit then paid p n d.amount else stop s rs tr
    else stop s rs tr

def priced (a : Ambient) (s : State) (caller peer : Nat) (d : Order) (static : Bool)
    (n : Nat) (rs : List Answer) (tr : Trace) : Verdict :=
  ask s rs tr (token s) balanceOf [a.self] fun r rest calls =>
    Trade.priceThen s rest calls (settle a s caller peer d static rest calls n)
      (price d.exact r a.balance n)

/-- The output quote is an arbitrary word until a peer contract is linked.
    The pure ABI branch includes zero and a quote inconsistent with the fill. -/
def resolved (a : Ambient) (s : State) (caller peer : Nat) (d : Order) (static : Bool)
    (rs : List Answer) (tr : Trace) : Verdict :=
  if d.admissible a peer then
    match d.exact with
    | .input => priced a s caller peer d static d.amount rs tr
    | .output => ask s rs tr peer peerPrice [d.amount] (priced a s caller peer d static)
  else stop s rs tr

def quote (a : Ambient) (s : State) (caller : Nat) (d : Order)
    (static : Bool) (rs : List Answer) : Verdict :=
  if a.value = 0 then
    match d.market with
    | .token => ask s rs [] (factory s) registry [d.address] fun peer rest calls =>
        resolved a s caller peer d static rest calls
    | .exchange =>
      if d.recipient = some a.self then stop s rs
      else resolved a s caller d.address d static rs []
  else stop s rs

end FormalEVM.DSL.Exchange.Full.Route
