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

/-- Link labels and order come from the deployment plan. Type names are local
    to the source. Check all link annotations against their declaration before
    erasing entity names from the contract and the ABI. -/
private def schema (addresses : List Nat) (base : Bindings) (ts : Tokens) :
    Except String (Catalog × Bindings × Tokens) := do
  unless addresses.all (fun n => 10 < n && n < 2^160) && decide addresses.Nodup do
    throw "pool needs distinct nonzero addresses outside Cancun precompiles"
  match addresses, ts with
  | [pool,a,b], "endpoint" :: asset :: "using" :: "TokenABI" :: "certified" :: "Token" ::
      "links" :: "distinct" :: "{" :: "pool" :: ":" :: "address" ::
      "assetA" :: ":" :: ta :: "assetB" :: ":" :: tb :: "}" ::
      "entity" :: provider :: "(" :: "owner" :: ":" :: "address" :: ")" ::
      "{" :: "units" :: ":" :: "UInt" :: "}" :: rest =>
    unless ta == asset && tb == asset do throw ("expected two links of type " ++ asset)
    let links : Bindings := [("pool",⟨.address,.addr pool,false⟩),
      ("assetA",⟨.entity asset,.addr a,false⟩), ("assetB",⟨.entity asset,.addr b,false⟩)]
    for (key,_) in base do fresh {} links key
    let bindings := links ++ base
    fresh {} bindings asset
    let types : Catalog :=
      {entities := [(asset,[])],endpoints := [(asset,Standard.TokenABI,.certified "Token")]}
    fresh types bindings provider
    return ({types with entities := (provider,["units"]) :: types.entities},bindings,rest)
  | [pool,a,b,c], "const" :: scale :: "=" :: more =>
    let (factor, "entity" :: coin :: "(" :: "owner" :: ":" :: "address" :: ")" ::
        "using" :: "TokenABI" :: "certified" :: "Token" :: "{" :: "reserve" :: ":" :: "UInt" ::
        "accrued" :: ":" :: "UInt" :: "}" :: "links" :: "distinct" :: "{" ::
        "pool" :: ":" :: "address" :: "coinA" :: ":" :: ta :: "coinB" :: ":" :: tb ::
        "coinC" :: ":" :: tc :: "}" :: rest) ← value {} [] more
      | throw "expected a token entity and three certified links"
    unless ta == coin && tb == coin && tc == coin do throw ("expected three links of type " ++ coin)
    let bindings : Bindings := ("pool",⟨.address,.addr pool,false⟩) :: ("coinA",⟨.entity coin,.addr a,false⟩) ::
      ("coinB",⟨.entity coin,.addr b,false⟩) :: ("coinC",⟨.entity coin,.addr c,false⟩) :: base
    fresh {} bindings coin
    let types : Catalog :=
      {entities := [(coin,["reserve","accrued"])],
       endpoints := [(coin,Standard.TokenABI,.certified "Token")]}
    fresh types bindings scale
    unless factor.kind == .nat do throw "expected UInt scale"
    return (types,(scale,factor) :: bindings,rest)
  | _,_ => throw "expected a certified token schema with matching link count"

/-- For smaller multipliers the 2^161 quote cap can alter a price on reserves
    up to 10^24. Strictly positive fees support strict growth. -/
def supportedRate (n : Nat) : Bool := 343 ≤ n && n < 1000

/-- Parse the contract after the deployment block and specialize its links.
    Builds an ordinary Contract, independently of all compiled pool models. -/
def parseWithRate (raw addresses : List Nat) : Except String (Contract × Option Nat) := do
  let "contract" :: name :: "{" :: "guard" :: "transient" :: ts ← tokens raw
    | throw "expected a pool contract with guard transient"
  fresh {} [] name
  let (rate,ts) ← match name,ts with
    | "V1","const" :: key :: "=" :: rawRate :: rest
    | "Liquidity","const" :: key :: "=" :: rawRate :: rest => do
      let n ← literal rawRate
      unless supportedRate n do throw "netPermille must be between 343 and 999"
      pure (some (key,n),rest)
    | _,_ => pure (none,ts)
  let constants : Bindings := match rate with
    | some (key,n) => [(key,⟨.nat,.lit n,false⟩)]
    | none => []
  let (types,base,ts) ← schema addresses constants ts
  let fields := types.entities.flatMap Prod.snd
  let (xs,addrs,env,ts) ← state types 16 base ts
  let (types,ts) ← runParser (Curve.declarations types env 16 ts)
  let (is,ts) ← invariants types env 16 ts
  let (es,ts) ← events 16 ts
  let ms ← plainMethods types true env 32 ts
  let c : Contract :=
    {name,scalars := xs,addresses := addrs,fields,invariants := is,
     events := es,methods := ms,transient := true}
  unless c.valid do throw "invalid pool methods, invariants or ABI"
  return (c,rate.map Prod.snd)

def parse (raw addresses : List Nat) : Except String Contract := do
  return (← parseWithRate raw addresses).1

/-- A custom fee is part of the source claim. The same parse must produce
    both the declared parameter and the complete executable contract. -/
structure PricedTranslation (raw addresses : List Nat) (c : Contract) (netPermille : Nat) : Prop where
  decoded : (parseWithRate raw addresses).toOption = some (c,some netPermille)

/-- A source with literal pricing has no named override. Its complete AST
    still has to match the contract specialized at those exact literals. -/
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
