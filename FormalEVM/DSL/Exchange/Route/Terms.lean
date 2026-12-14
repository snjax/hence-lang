import FormalEVM.DSL.Exchange.Route.Spec

namespace FormalEVM.DSL.Exchange.Full.Route.Build
open Expr Liquidity
open Service (Action Entry Answer)
open Liquidity.Term

def paid (peer : Expr) (sig : Signature) (args : List Expr) (wei : Expr) : Action :=
  .rule ⟨[],.call {target := peer,method := sig,args,dependency := .abi}⟩ (some wei)

/-- i counts answers before transferFrom, so its boolean is response i
    and the paid call supplies response i+1. -/
def forward (e : Exact) (i : Nat) (target to sold eth tokens : Expr) : List Action := [
  request asset transferFrom [sender,who,sold], Term.demand (response i),
  paid target (swap e) [tokens,arg 3,to] eth,
  Trade.Build.purchase "EthPurchase" sold eth]

def returning (e : Exact) (i : Nat) (p : Expr) : Expr :=
  if e == .input then response (i+1) else p

def settle (e : Exact) (i : Nat) (target to n p : Expr) : List Action :=
  match e with
  | .input => Term.demand ((arg 2).le p) :: forward e i target to n p (arg 1)
  | .output => Term.demand (p.le (arg 1)) :: Term.demand (n.le (arg 2)) ::
      forward e i target to p n (arg 0)

def price (e : Exact) (i : Nat) (n : Expr) :=
  Trade.Build.result e (response i) cash n

def priced (e : Exact) (i : Nat) (target to n : Expr) : List Action :=
  readReserve :: Trade.Build.arithmetic e (response i) cash n
    (settle e (i+1) target to n (price e i n))

def priceOut (e : Exact) (i : Nat) (n : Expr) :=
  returning e (i+1) (price e i n)

def resolved (e : Exact) (i : Nat) (target to : Expr) : List Action :=
  match e with
  | .input => priced e i target to (arg 0)
  | .output => request target peerPrice [arg 0] :: priced e (i+1) target to (response i)

def value (e : Exact) (i : Nat) : Expr :=
  match e with
  | .input => priceOut e i (arg 0)
  | .output => priceOut e (i+1) (response i)

def gate (e : Exact) (i : Nat) (target to : Expr) : List Action :=
  let go := Term.demand ((lit 0).lt (arg 2)) :: Term.demand (target.ne who) ::
    Term.demand (target.ne (addr 0)) :: resolved e i target to
  Term.check (arg 0) :: Term.check (arg 1) :: Term.check (arg 2) :: Term.check (arg 3) ::
    Term.check to :: Term.check target :: Term.demand (Trade.Build.timestamp.le (arg 3)) ::
    Term.demand ((lit 0).lt (arg 0)) :: match e with
    | .input => Term.demand ((lit 0).lt (arg 1)) :: go
    | .output => go

def destination (d : Order) := Trade.Build.buyer d.recipient 4
def last (d : Order) := arg (if d.recipient.isSome then 5 else 4)
def count (d : Order) := if d.market == .token then 1 else 0

def actions (d : Order) : List Action :=
  let to := destination d
  let i := count d
  match d.market with
  | .token =>
    Term.check (last d) :: request (scalar "factory") registry [last d] ::
      Term.check (response 0) :: gate d.exact i (response 0) to
  | .exchange =>
    let go := gate d.exact i (last d) to
    if d.recipient.isSome then Term.demand ((arg 4).ne who) :: go else go

def types (d : Order) : List Ty :=
  [.uint,.uint,.uint,.uint,.address] ++ (if d.recipient.isSome then [.address] else [])

def entry (d : Order) : Entry :=
  ⟨d.name,types d,[.uint],false,.finish (actions d) [value d.exact (count d)]⟩

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

theorem mapped (d : Order) (a : Ambient) (s : State) (caller : Nat) (static : Bool)
    (rs : List Answer) :
    program.execute (.named d.name) a {sender := caller,args := d.args,read := s,static} rs =
    (entry d).execute a.value
      {sender := caller,args := d.args,read := a.inject s,static} rs := by
  obtain ⟨market,exact,_,_,_,_,to,_⟩ := d
  cases market <;> cases exact <;> cases to <;> rfl

end FormalEVM.DSL.Exchange.Full.Route.Build
