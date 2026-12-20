import Hence.DSL.Source.Methods
import Hence.DSL.Standard

/- A closed parser for two- and three-asset pool contracts. No application macros or
   Lean commands are elaborated from the user's file. The deploy block is
   separately interpreted by PoolPlan, which proves the link addresses. -/
namespace Hence.DSL.PoolSource

open Source

def deployment (raw : List Nat) : List Nat := raw.takeWhile (· != 125) ++ [125]

def tokens (raw : List Nat) : Except String Tokens := do
  unless raw.length ≤ 6144 do throw "pool project exceeds 6144 bytes"
  let prefixBytes := deployment raw
  unless prefixBytes.length ≤ 1024 do throw "deploy block exceeds 1024 bytes"
  tokenize (raw.drop prefixBytes.length)

private def schema (addresses : List Nat) (ts : Tokens) :
    Except String (List String × Bindings × Tokens) := do
  unless addresses.all (fun n => 10 < n && n < 2^160) && decide addresses.Nodup do
    throw "pool needs distinct nonzero addresses outside Cancun precompiles"
  match addresses, ts with
  | [pool,a,b], "endpoint" :: "Asset" :: "using" :: "TokenABI" :: "certified" :: "Token" ::
      "links" :: "distinct" :: "{" :: "pool" :: ":" :: "address" ::
      "assetA" :: ":" :: "Asset" :: "assetB" :: ":" :: "Asset" :: "}" ::
      "entity" :: "Provider" :: "(" :: "owner" :: ":" :: "address" :: ")" ::
      "{" :: "units" :: ":" :: "UInt" :: "}" :: rest =>
    return (["units"],[("pool",⟨.address,.addr pool,false⟩),("assetA",⟨.entity "Asset",.addr a,false⟩),
            ("assetB",⟨.entity "Asset",.addr b,false⟩)],rest)
  | [pool,a,b,c], "const" :: scale :: "=" :: more =>
    let (factor, "entity" :: "Coin" :: "(" :: "owner" :: ":" :: "address" :: ")" ::
        "using" :: "TokenABI" :: "certified" :: "Token" :: "{" :: "reserve" :: ":" :: "UInt" ::
        "accrued" :: ":" :: "UInt" :: "}" :: "links" :: "distinct" :: "{" ::
        "pool" :: ":" :: "address" :: "coinA" :: ":" :: "Coin" :: "coinB" :: ":" :: "Coin" ::
        "coinC" :: ":" :: "Coin" :: "}" :: rest) ← value {} [] more
      | throw "expected a Coin schema and three certified links"
    let bindings : Bindings := [("pool",⟨.address,.addr pool,false⟩),("coinA",⟨.entity "Coin",.addr a,false⟩),
      ("coinB",⟨.entity "Coin",.addr b,false⟩),("coinC",⟨.entity "Coin",.addr c,false⟩)]
    fresh {} bindings scale
    unless factor.kind == .nat do throw "expected UInt scale"
    return (["reserve","accrued"],(scale,factor) :: bindings,rest)
  | _,_ => throw "expected a certified token schema with matching link count"

/-- Parse the contract after the deployment block and specialize its links.
    Builds an ordinary Contract, independently of all compiled pool models. -/
def parseWithRate (raw addresses : List Nat) : Except String (Contract × Option Nat) := do
  let "contract" :: name :: "{" :: "guard" :: "transient" :: ts ← tokens raw
    | throw "expected a pool contract with guard transient"
  fresh {} [] name
  let (rate,ts) ← match name,ts with
    | "V1","const" :: "netPermille" :: "=" :: rawRate :: rest
    | "Liquidity","const" :: "netPermille" :: "=" :: rawRate :: rest => do
      let n ← literal rawRate
      -- For smaller multipliers the 2^161 quote cap can alter a price
      -- on reserves up to 10^24. Strictly positive fees support strict growth.
      unless 343 ≤ n && n < 1000 do throw "netPermille must be between 343 and 999"
      pure (some n,rest)
    | _,_ => pure (none,ts)
  let (fields,base,ts) ← schema addresses ts
  let base := match rate with
    | some n => ("netPermille",⟨.nat,.lit n,false⟩) :: base
    | none => base
  let types : Catalog := if addresses.length == 3 then
    {entities := [("Asset",[]),("Provider",fields)],
     endpoints := [("Asset",Standard.TokenABI,.certified "Token")]}
  else
    {entities := [("Coin",fields)],endpoints := [("Coin",Standard.TokenABI,.certified "Token")]}
  let (xs,addrs,env,ts) ← state types 16 base ts
  let (types,ts) ← runParser (Curve.declarations types env 16 ts)
  let (is,ts) ← invariants types env 16 ts
  let (es,ts) ← events 16 ts
  let ms ← plainMethods types true env 32 ts
  let c : Contract :=
    {name,scalars := xs,addresses := addrs,fields,invariants := is,
     events := es,methods := ms,transient := true}
  unless c.valid do throw "invalid pool methods, invariants or ABI"
  return (c,rate)

def parse (raw addresses : List Nat) : Except String Contract := do
  return (← parseWithRate raw addresses).1

/-- A custom fee is part of the source claim. The same parse must produce
    both the declared parameter and the complete executable contract. -/
structure PricedTranslation (raw addresses : List Nat) (c : Contract) (netPermille : Nat) : Prop where
  decoded : (parseWithRate raw addresses).toOption = some (c,some netPermille)

/-- A fixed-price declaration must omit the override. This remains distinct
    from an explicit parameter even when the two contracts have equal ASTs. -/
structure Translation (raw addresses : List Nat) (c : Contract) : Prop where
  decoded : (parseWithRate raw addresses).toOption = some (c,none)

variable {raw addresses : List Nat} {c d : Contract} {m n : Nat}

theorem PricedTranslation.unique (h : PricedTranslation raw addresses c n)
    (other : PricedTranslation raw addresses d m) : c = d ∧ n = m := by
  simpa using h.decoded.symm.trans other.decoded

theorem PricedTranslation.explicit (h : PricedTranslation raw addresses c n) :
    ¬Translation raw addresses d := by
  intro other
  have same := h.decoded.symm.trans other.decoded
  simp at same

end Hence.DSL.PoolSource
