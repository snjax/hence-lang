import FormalEVM.DSL.Exchange.Trade.Spec
import FormalEVM.DSL.Exchange.Liquidity.Terms

namespace FormalEVM.DSL.Exchange.Full.Trade.Build
open Expr
open Service (Action Entry Body Answer)
open Liquidity
open Liquidity.Term

def top : Exact → Expr → Expr → Expr → Expr
  | .input, _,y,n => (n.mul (lit 997)).mul y
  | .output,x,_,n => (x.mul n).mul (lit 1000)

def bottom : Exact → Expr → Expr → Expr → Expr
  | .input,x,_,n => (x.mul (lit 1000)).add (n.mul (lit 997))
  | .output,_,y,n => (y.sub n).mul (lit 997)

def result (e : Exact) (x y n : Expr) : Expr :=
  let q := (top e x y n).div (bottom e x y n)
  match e with
  | .input => q
  | .output => q.add (lit 1)

def arithmetic (e : Exact) (x y n : Expr) (next : List Action) : List Action :=
  let confirm := Term.check (top e x y n) :: Term.check (bottom e x y n) ::
    Term.fits (top e x y n) :: Term.fits (bottom e x y n) :: Term.check (result e x y n) :: next
  Term.check x :: Term.check y :: Term.check n :: Term.demand ((lit 0).lt x) ::
    Term.demand ((lit 0).lt y) :: match e with
    | .input => confirm
    | .output => Term.demand (n.lt y) :: confirm

def buyer (to : Option Nat) (index : Nat) : Expr := if to.isSome then arg index else sender

def allowed (to : Option Nat) (index : Nat) (next : List Action) : List Action :=
  if to.isSome then Term.check (arg index) :: Term.demand ((arg index).ne who) ::
      Term.demand ((arg index).ne (addr 0)) :: next
  else next

def purchase (event : String) (sold bought : Expr) :=
  Term.event event [.address,.uint,.uint] [sender,sold,bought]

def sellETH (to sold bought : Expr) (silent : Bool) : List Action :=
  request asset Liquidity.transfer [to,bought] :: Term.demand (response 1) ::
    purchase "TokenPurchase" sold bought :: (if silent then [Term.check bought] else [])

def sellToken (to sold bought : Expr) : List Action := [
  .send to bought, request asset Liquidity.transferFrom [sender,who,sold],
  Term.demand (response 1),purchase "EthPurchase" sold bought]

def tail (d : Direction) (e : Exact) (to n limit p : Expr) (silent : Bool) : List Action :=
  match d,e with
  | .ethToToken,.input => Term.demand (limit.le p) :: sellETH to n p silent
  | .ethToToken,.output =>
    let refund := limit.sub p
    Term.check refund :: .send sender refund [(lit 0).lt refund] :: sellETH to p n false
  | .tokenToEth,.input => Term.demand (limit.le p) :: sellToken to n p
  | .tokenToEth,.output => Term.demand (p.le limit) :: sellToken to p n

def x : Direction → Expr
  | .ethToToken => cash.sub value
  | .tokenToEth => response 0

def y : Direction → Expr
  | .ethToToken => response 0
  | .tokenToEth => cash

def execution (d : Direction) (e : Exact) (n limit to : Expr) (silent : Bool) : List Action :=
  let rest := arithmetic e (x d) (y d) n (tail d e to n limit (result e (x d) (y d) n) silent)
  match d with
  | .ethToToken => Term.check (x d) :: rest
  | .tokenToEth => rest

def timestamp := scalar "$timestamp"

def ether (e : Exact) (q deadline to : Expr) (silent : Bool) : List Action :=
  let next := readReserve :: match e with
    | .input => execution .ethToToken .input value q to silent
    | .output => execution .ethToToken .output q value to false
  Term.check q :: Term.check deadline :: Term.check to :: Term.demand (timestamp.le deadline) ::
    match e with
    | .input => Term.demand ((lit 0).lt value) :: Term.demand ((lit 0).lt q) :: next
    | .output => Term.demand ((lit 0).lt q) :: Term.demand ((lit 0).lt value) :: next

def token (e : Exact) (to : Expr) : List Action :=
  let next := readReserve :: execution .tokenToEth e (arg 0) (arg 1) to false
  Term.check (arg 0) :: Term.check (arg 1) :: Term.check (arg 2) :: Term.check to ::
    Term.demand (timestamp.le (arg 2)) :: Term.demand ((lit 0).lt (arg 0)) ::
    match e with
    | .input => Term.demand ((lit 0).lt (arg 1)) :: next
    | .output => next

def actions : Order → List Action
  | .ether e _ _ to => allowed to 2 (ether e (arg 0) (arg 1) (buyer to 2) false)
  | .token e _ _ _ to => allowed to 3 (token e (buyer to 3))
  | .receive => ether .input (lit 1) timestamp sender true

def types : Order → List Ty
  | .ether _ _ _ to => .uint :: .uint :: (if to.isSome then [.address] else [])
  | .token _ _ _ _ to => .uint :: .uint :: .uint :: (if to.isSome then [.address] else [])
  | .receive => []

def outputs : Order → List Ty | .receive => [] | _ => [.uint]

def values : Order → List Expr
  | .ether e .. => [result e (x .ethToToken) (y .ethToToken) (if e == .input then value else arg 0)]
  | .token e .. => [result e (x .tokenToEth) (y .tokenToEth) (arg 0)]
  | .receive => []

def entry (order : Order) : Entry :=
  ⟨match order.target with | .named n => n | _ => "",types order,outputs order,
    order.payable,.finish (actions order) (values order)⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem mapped (order : Order) (a : Ambient) (s : State) (caller : Nat) (static : Bool)
    (rs : List Answer) :
    program.execute order.target a {sender := caller,args := order.args,read := s,static} rs =
    (entry order).execute a.value
      {sender := caller,args := order.args,read := a.inject s,static} rs := by
  cases order with
  | receive =>
    simp only [entry,Entry.execute,Order.args,Order.payable,types,List.length_nil,
      beq_self_eq_true,List.zip_nil_left,List.all_nil,Bool.or_true,Bool.and_true,ite_true]
    rfl
  | ether e _ _ to | token e _ _ _ to => cases e <;> cases to <;> rfl

end FormalEVM.DSL.Exchange.Full.Trade.Build
