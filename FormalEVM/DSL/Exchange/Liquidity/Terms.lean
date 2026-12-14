import FormalEVM.DSL.Exchange.Liquidity.Spec
import FormalEVM.DSL.Exchange.Full

/- Factor the elaborated actions into proof blocks. The final two identities
   tie every block to the actual entry selected by the full .fem source. -/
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

def fresh : Body := .finish (
  demand ((scalar "factory").ne (addr 0)) :: demand (asset.ne (addr 0)) ::
  demand ((lit (10^9)).le value) ::
  request (scalar "factory") registry [asset] :: demand ((response 0).eq who) :: seed) [cash]

def deposit := ((value.mul (response 0)).div (cash.sub value)).add (lit 1)
def minted := (value.mul shares).div (cash.sub value)

def mint : List Action := act (.write units (.credit minted)) ::
  act (.write shares (.credit minted)) :: contribute deposit minted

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

def burn : List Action := [
  act (.write units (.debit (arg 0))),act (.write shares (.debit (arg 0))),
  .send sender eth,request asset transfer [sender,tokens],demand (response 1),
  event "RemoveLiquidity" [.address,.uint,.uint] [sender,eth,tokens],
  event "Transfer" [.address,.address,.uint] [sender,addr 0,arg 0]]

def withdraw : List Action :=
  fits ((arg 0).mul cash) :: fits ((arg 0).mul (response 0)) :: check eth :: check tokens ::
  demand ((arg 1).le eth) :: demand ((arg 2).le tokens) :: check sender ::
  demand ((arg 0).le units) :: burn

def redemption : Entry :=
  ⟨"removeLiquidity",[.uint,.uint,.uint,.uint],[.uint,.uint],false,
    .finish (demand ((lit 0).lt (arg 0)) :: demand ((scalar "$timestamp").lt (arg 3)) ::
      demand ((lit 0).lt (arg 1)) :: demand ((lit 0).lt (arg 2)) ::
      demand ((lit 0).lt shares) :: readReserve :: withdraw) [eth,tokens]⟩

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem add_entry (a : Ambient) (c : Context) (rs : List Answer) :
    program.execute (.named "addLiquidity") a c rs =
      issuance.execute a.value {c with read := a.inject c.read} rs := rfl

theorem remove_entry (a : Ambient) (c : Context) (rs : List Answer) :
    program.execute (.named "removeLiquidity") a c rs =
      redemption.execute a.value {c with read := a.inject c.read} rs := rfl

end FormalEVM.DSL.Exchange.Full.Liquidity.Term
