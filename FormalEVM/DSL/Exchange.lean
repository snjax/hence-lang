import FormalEVM.DSL.Exchange.Fee
import FormalEVM.DSL.LP
import FormalEVM.DSL.Includes
import FormalEVM.DSL.Ambient

/- Historical Exchange subset. The token reserve comes from a view call,
   ETH from the current call frame. Neither is a stored accounting reserve. -/
namespace FormalEVM.DSL.Exchange

def token (s : State) := s (.scalar "token")
def factory (s : State) := s (.scalar "factory")

inductive Direction where
  | ethToToken | tokenToEth
  deriving Repr, DecidableEq

inductive Exact where
  | input | output
  deriving Repr, DecidableEq

def quoteName : Direction → Exact → String
  | .ethToToken,.input => "getEthToTokenInputPrice"
  | .ethToToken,.output => "getEthToTokenOutputPrice"
  | .tokenToEth,.input => "getTokenToEthInputPrice"
  | .tokenToEth,.output => "getTokenToEthOutputPrice"

def setup : Method :=
  {name := "setup",inputs := [.address],mutability := .nonpayable,output := .unit,
   body := [⟨[],.require (.eq (.scalar "factory") (.addr 0)) none⟩,
            ⟨[],.require (.eq (.scalar "token") (.addr 0)) none⟩,
            ⟨[],.require (.ne (.arg 0) (.addr 0)) none⟩,
            ⟨[],.write (.scalar "factory") (.assign .sender)⟩,
            ⟨[],.write (.scalar "token") (.assign (.arg 0))⟩,
            ⟨[],.write (.scalar "tokenName") (.assign (.lit LP.nameWord))⟩,
            ⟨[],.write (.scalar "tokenSymbol") (.assign (.lit LP.symbolWord))⟩,
            ⟨[],.write (.scalar "tokenDecimals") (.assign (.lit 18))⟩],
   result := .lit 0}

def getAddress (key : String) : Method :=
  {name := key ++ "Address", inputs := [], output := .address,
   mutability := .view, result := .scalar key}

def balanceOf : Signature := ⟨"balanceOf",[.address],.uint,.view⟩

def query : Interaction :=
  ⟨.scalar "token",balanceOf,[.scalar "$self"],.abi,.closed⟩

def demand (e : Expr) : Rule := ⟨[],.require e none⟩
def check (e : Expr) : Rule := ⟨[],.check e⟩

def priceMethod (name : String) (exact : Exact) (x y : Expr) : Method :=
  let n := Expr.arg 0
  let (extra,num,den) := match exact with
    | .input => ([],Expr.mul (.mul n (.lit swapNet)) y,
        Expr.add (.mul x (.lit swapScale)) (.mul n (.lit swapNet)))
    | .output => ([demand (.lt n y)],Expr.mul (.mul x n) (.lit swapScale),
        Expr.mul (.sub y n) (.lit swapNet))
  let price := match exact with
    | .input => Expr.div num den
    | .output => Expr.add (.div num den) (.lit 1)
  {name,inputs := [.uint],output := .uint,mutability := .view,result := price,
   body := [demand (.lt (.lit 0) n),⟨[],.call query⟩,check x,check y,check n,
            demand (.lt (.lit 0) x),demand (.lt (.lit 0) y)] ++ extra ++
           [check num,check den,demand (.lt num (.lit (2^256))),
            demand (.lt den (.lit (2^256))),check price]}

def quote (d : Direction) (e : Exact) : Method :=
  match d with
  | .ethToToken => priceMethod (quoteName d e) e (.scalar "$balance") (.response 0)
  | .tokenToEth => priceMethod (quoteName d e) e (.response 0) (.scalar "$balance")

/-- Each equivalence pins one branch of the metadata. The second one
    excludes arbitrary words when the token is nonzero. -/
def metadata (key : String) (n : Nat) : List Invariant :=
  let unset := Expr.eq (.scalar "token") (.addr 0)
  [.holds (.eq (.eq (.scalar key) (.lit 0)) unset),
   .holds (.ne (.eq (.scalar key) (.lit n)) unset)]

def ledger := {LP.contract with methods := LP.contract.methods.drop 3}

def contract : Contract := {ledger with
  name := "Exchange"
  addresses := ["factory","token","$self"]
  scalars := ["shares","tokenName","tokenSymbol","tokenDecimals","$balance","$timestamp","$value"]
  invariants := ledger.invariants ++ metadata "tokenName" LP.nameWord ++
    metadata "tokenSymbol" LP.symbolWord ++ metadata "tokenDecimals" 18
  methods := ledger.methods ++
    [setup,getAddress "factory",getAddress "token",LP.read "name" [] (.scalar "tokenName"),
     LP.read "symbol" [] (.scalar "tokenSymbol"),LP.read "decimals" [] (.scalar "tokenDecimals"),
     quote .ethToToken .input,quote .ethToToken .output,quote .tokenToEth .input,
     quote .tokenToEth .output]}

set_option maxHeartbeats 2400000
theorem valid : contract.valid = true := by decide +kernel
theorem includes : contract.includes ledger = true := by decide +kernel
theorem lpIncludes : LP.contract.includes ledger = true := by decide +kernel

end FormalEVM.DSL.Exchange
