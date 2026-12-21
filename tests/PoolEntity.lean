import Hence.DSL.PoolSource
import Hence.DSL.Source

open Hence.DSL

namespace PoolEntityTests

def stable := include_str "../examples/pools/projects/FullStable.hence"
def v1 := include_str "../examples/pools/projects/FullV1.hence"
def lp := include_str "../examples/pools/projects/FullLiquidity.hence"
def priced := include_str "../examples/pools/projects/FeeLiquidity.hence"

def pair := [("pool",256),("assetA",30),("assetB",40)]
def triple := [("pool",257),("coinA",30),("coinB",40),("coinC",50)]

def parse (s : String) (links : List (String × Nat)) :=
  (PoolSource.parseWithRate (s.toUTF8.data.toList.map UInt8.toNat) (links.map Prod.snd)).toOption

/-- Both the pool verifier and the standalone parser must recover the same
    original model, including the ABI, trust labels and linked addresses. -/
def preserves (original renamed : String) (links : List (String × Nat)) : Bool := Id.run do
  let some (c,rate) := parse original links | return false
  let bytes := renamed.toUTF8.data.toList.map UInt8.toNat
  let body := bytes.drop (PoolSource.deployment bytes).length
  let i : Source.Imports := {interfaces := [("TokenABI",Standard.TokenABI)],links}
  return original != renamed && parse renamed links == some (c,rate) &&
    (Source.parse body i).toOption == some ⟨c,[]⟩

def pool := stable.replace "Coin" "Asset"
def rename (s : String) := (s.replace "Asset" "TokenSide").replace "Provider" "Owner"

#guard preserves stable pool triple
#guard preserves stable (stable.replace "Coin" "ReserveToken42") triple
#guard [v1,lp,priced].all (fun s => preserves s (rename s) pair)

-- A partial rename, capture or weakened dependency must fail even when
-- the affected parameter has the same ABI representation as an address.
#guard [("coinA: Asset","coinA: Coin"),("coinB: Asset","coinB: address"),
    ("coinC: Asset","coinC: Other"),("token: Asset","token: Coin"),
    ("asset: Asset","asset: Coin"),("Asset","pool"),("Asset","scale"),
    ("Asset","provider"),("Asset","UInt"),("Asset","7Bad"),
    ("links distinct","links"),("certified Token","assumed Token")].all fun (a,b) =>
  (parse (pool.replace a b) triple).isNone

#guard [("assetA: TokenSide","assetA: Owner"),("assetB: TokenSide","assetB: Asset"),
    ("TokenSide","Owner"),("TokenSide","netPermille"),("Owner","assetB"),
    ("Owner","address"),("sum(Owner.units)","sum(Provider.units)"),
    ("asset: TokenSide","asset: Asset"),("certified Token","certified Other")].all fun (a,b) =>
  (parse ((rename priced).replace a b) pair).isNone

-- Renaming the type cannot conceal a real change of token in the AST.
#guard match parse pool triple, parse (pool.replace "collect(coinB, lots)" "collect(coinC, lots)") triple with
  | some (before,_), some (after,_) => before.abi == after.abi && before != after
  | _,_ => false

end PoolEntityTests
