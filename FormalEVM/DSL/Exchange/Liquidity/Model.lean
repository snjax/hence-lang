import FormalEVM.DSL.Exchange.Liquidity.Spec

/- Factor the elaborated actions into proof blocks. -/
namespace FormalEVM.DSL.Exchange.Full.Liquidity.Term
open Service (Action Body Entry Answer)
open Expr

def act (v : Clause) : Action := .rule ⟨[],v⟩
def demand (p : Expr) := act (.require p none)
def check (e : Expr) := act (.check e)
def request (t : Expr) (m : Signature) (args : List Expr) :=
  act (.call {target := t,method := m,args,dependency := .abi})
def event (name : String) (inputs : List Ty) (args : List Expr) :=
  act (.emit ⟨name,inputs,args⟩)
def shares := scalar "shares"
def units := field "units" sender
def value := scalar "$value"
def cash := scalar "$balance"
def who := scalar "$self"
def asset := scalar "token"
def fits (e : Expr) := demand (e.lt (lit (2^256)))
def readReserve := request asset balanceOf [who]

def contribute (tokens minted : Expr) : List Action := [
  check tokens,check minted,request asset transferFrom [sender,who,tokens],
  demand (response 1),
  event "AddLiquidity" [.address,.uint,.uint] [sender,value,tokens],
  event "Transfer" [.address,.address,.uint] [addr 0,sender,minted]]

def seed : List Action := act (.write shares (.assign cash)) ::
  act (.write units (.assign cash)) :: contribute (arg 1) cash

/-- Preserve the comparison written in the DSL. The common entry guard also
    requires a positive payment, so the effective minimum is at least one.
    A strict comparison against the largest word admits no payment. -/
structure Floor where
  strict : Bool
  amount : Nat
  deriving DecidableEq, Repr

def Floor.minimum (x : Floor) := if x.strict then x.amount + 1 else max 1 x.amount

def Floor.test (x : Floor) : Expr :=
  if x.strict then (lit x.amount).lt value else (lit x.amount).le value

def defaultFloor : Floor := ⟨false,10^9⟩

def freshWith (floor : Floor) : Body := .finish (
  demand ((scalar "factory").ne (addr 0)) :: demand (asset.ne (addr 0)) ::
  demand floor.test ::
  request (scalar "factory") registry [asset] :: demand ((response 0).eq who) :: seed) [cash]

def fresh : Body := freshWith defaultFloor

def deposit := ((value.mul (response 0)).div (cash.sub value)).add (lit 1)
def minted := (value.mul shares).div (cash.sub value)

abbrev mintPair (deposit minted : Expr) : List Action := act (.write units (.credit minted)) ::
  act (.write shares (.credit minted)) :: contribute deposit minted

def mint := mintPair deposit minted

def price : List Action :=
  fits (value.mul (response 0)) :: fits (value.mul shares) :: check deposit :: check minted ::
  demand (deposit.le (arg 1)) :: demand ((arg 0).le minted) :: fits (shares.add minted) :: mint

def funded : Body := .finish (
  demand ((lit 0).lt (arg 0)) :: check (cash.sub value) :: readReserve :: price) [minted]

def issuance : Entry :=
  ⟨"addLiquidity",[.uint,.uint,.uint],[.uint],true,
    .branch [demand ((scalar "$timestamp").lt (arg 2)),demand ((lit 0).lt (arg 1)),
      demand ((lit 0).lt value),check sender] ((lit 0).lt shares) funded fresh⟩

def eth := ((arg 0).mul cash).div shares
def tokens := ((arg 0).mul (response 0)).div shares

abbrev burnPair (eth tokens : Expr) : List Action := [
  act (.write units (.debit (arg 0))),act (.write shares (.debit (arg 0))),
  .send sender eth,request asset transfer [sender,tokens],demand (response 1),
  event "RemoveLiquidity" [.address,.uint,.uint] [sender,eth,tokens],
  event "Transfer" [.address,.address,.uint] [sender,addr 0,arg 0]]

def burn := burnPair eth tokens

def withdraw : List Action :=
  fits ((arg 0).mul cash) :: fits ((arg 0).mul (response 0)) :: check eth :: check tokens ::
  demand ((arg 1).le eth) :: demand ((arg 2).le tokens) :: check sender ::
  demand ((arg 0).le units) :: burn

def redemption : Entry :=
  ⟨"removeLiquidity",[.uint,.uint,.uint,.uint],[.uint,.uint],false,
    .finish (demand ((lit 0).lt (arg 0)) :: demand ((scalar "$timestamp").lt (arg 3)) ::
      demand ((lit 0).lt (arg 1)) :: demand ((lit 0).lt (arg 2)) ::
      demand ((lit 0).lt shares) :: readReserve :: withdraw) [eth,tokens]⟩

end FormalEVM.DSL.Exchange.Full.Liquidity.Term
