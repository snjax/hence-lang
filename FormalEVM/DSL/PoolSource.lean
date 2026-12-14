import FormalEVM.DSL.PoolSource.Blocks

/- A closed parser for two- and three-asset pool contracts. No application macros or
   Lean commands are elaborated from the user's file. The deploy block is
   separately interpreted by PoolPlan, which proves the link addresses. -/
namespace FormalEVM.DSL.PoolSource

private def component : Tokens → Except String ((Ty × Bool) × Tokens)
  | "indexed" :: "address" :: ts => .ok ((.address,true),ts)
  | "address" :: ts => .ok ((.address,false),ts)
  | "indexed" :: "Nat" :: ts => .ok ((.uint,true),ts)
  | "Nat" :: ts => .ok ((.uint,false),ts)
  | _ => .error "expected event argument type"

def events : Nat → Tokens → Except String (List Event × Tokens)
  | 0, _ => .error "too many events"
  | n+1, "event" :: name :: ts => do
    fresh [] name
    let (args,more) ← arguments component ts
    let (es,rest) ← events n more
    return (⟨name,args.map Prod.fst,args.map Prod.snd⟩ :: es,rest)
  | _, ts => .ok ([],ts)

private def invariant (env : Bindings) : Tokens → Except String (Invariant × Tokens)
  | "sum" :: "(" :: "Provider" :: "." :: "units" :: ")" :: "=" :: ts => do
    let (rhs,rest) ← value env ts
    return (.sum "units" (← rhs.nat),rest)
  | ts => do
    let (p,rest) ← condition env ts
    return (.holds p,rest)

private def invariants (env : Bindings) : Nat → Tokens → Except String (List Invariant × Tokens)
  | 0, _ => .error "too many invariants"
  | n+1, "invariant" :: ts => do
    let (inv,more) ← invariant env ts
    let (is,rest) ← invariants env n more
    return (inv :: is,rest)
  | _, ts => .ok ([],ts)

def state : Nat → Bindings → Tokens → Except String (List String × List String × Bindings × Tokens)
  | 0, _, _ => .error "too many state declarations"
  | n+1, env, "state" :: name :: ts => do
    fresh env name
    if let ":" :: "address" :: more := ts then
      let (xs,addrs,env,rest) ← state n ((name,⟨.address,.scalar name,true⟩) :: env) more
      return (xs,name :: addrs,env,rest)
    let more ← match ts with
      | "," :: rest => pure ("state" :: rest)
      | ":" :: "Nat" :: rest => pure rest
      | _ => throw "expected state variable of type Nat"
    let (xs,addrs,env,rest) ← state n ((name,⟨.nat,.scalar name,true⟩) :: env) more
    return (name :: xs,addrs,env,rest)
  | _, env, ts => .ok ([],[],env,ts)

private def body (arity : Nat) (base env : Bindings) (defs : List Transition) (view : Bool)
    (ts : Tokens) : Except String Block := do
  match view,ts with
  | true, "=" :: more =>
    let (v,rest) ← value env more
    return ⟨[],some v,0,rest⟩
  | false, "{" :: more => block base arity 64 env defs 0 more
  | false, "=" :: fn :: more =>
    let i ← instantiate base env defs fn more
    let b ← block base arity 64 i.bindings i.earlier 0 i.body
    return {b with rest := i.rest}
  | _,_ => throw "expected an external method body"

private def method (base : Bindings) (defs : List Transition) (ts : Tokens) :
    Except String (Method × Tokens) := do
  let (view,name :: ts) := (match ts with
    | "view" :: more => (true,more)
    | _ => (false,ts))
    | throw "expected an external method name"
  fresh base name
  let (ps,more) ← arguments parameter ts
  let env ← parameters base ps false
  let b ← body ps.length base env defs view more
  let (ty,result) := match b.result with
    | some v => (v.kind.wire,v.expr)
    | none => (Ty.unit,Expr.lit 0)
  let sig : Signature := ⟨name,ps.map (·.kind.wire),ty,if view then .view else .nonpayable⟩
  return (⟨sig,guardCalls b.rules,result⟩,b.rest)

private def methods (base : Bindings) : Nat → List Transition → Tokens → Except String (List Method)
  | 0, _, _ => .error "too many methods"
  | _, _, ["}"] => .ok []
  | n+1, defs, "transition" :: name :: ts => do
    fresh base name
    if defs.any (·.name == name) then throw "duplicate transition"
    let (ps,"{" :: more) ← arguments parameter ts | throw "expected transition body"
    let env ← parameters base ps true
    let b ← block base ps.length 64 env defs 0 more
    let tr : Transition := ⟨name,ps,more.take (more.length - b.rest.length)⟩
    methods base n (tr :: defs) b.rest
  | n+1, defs, "external" :: ts => do
    let (m,rest) ← method base defs ts
    return m :: (← methods base n defs rest)
  | _, _, _ => .error "expected a transition, external method or end of contract"

private def schema (addresses : List Nat) (ts : Tokens) :
    Except String (List String × Bindings × Tokens) := do
  unless addresses.all (fun n => 10 < n && n < 2^160) && decide addresses.Nodup do
    throw "pool needs distinct nonzero addresses outside Cancun precompiles"
  match addresses, ts with
  | [pool,a,b], "endpoint" :: "Asset" :: "using" :: "TokenABI" :: "certified" :: "Token" ::
      "links" :: "distinct" :: "{" :: "pool" :: ":" :: "address" ::
      "assetA" :: ":" :: "Asset" :: "assetB" :: ":" :: "Asset" :: "}" ::
      "entity" :: "Provider" :: "(" :: "owner" :: ":" :: "address" :: ")" ::
      "{" :: "units" :: ":" :: "Nat" :: "}" :: rest =>
    return (["units"],[("pool",⟨.address,.addr pool,false⟩),("assetA",⟨.asset,.addr a,false⟩),
            ("assetB",⟨.asset,.addr b,false⟩)],rest)
  | [pool,a,b,c], "const" :: scale :: "=" :: more =>
    let (factor, "entity" :: "Coin" :: "(" :: "owner" :: ":" :: "address" :: ")" ::
        "using" :: "TokenABI" :: "certified" :: "Token" :: "{" :: "reserve" :: ":" :: "Nat" ::
        "accrued" :: ":" :: "Nat" :: "}" :: "links" :: "distinct" :: "{" ::
        "pool" :: ":" :: "address" :: "coinA" :: ":" :: "Coin" :: "coinB" :: ":" :: "Coin" ::
        "coinC" :: ":" :: "Coin" :: "}" :: rest) ← value [] more
      | throw "expected a Coin schema and three certified links"
    let bindings : Bindings := [("pool",⟨.address,.addr pool,false⟩),("coinA",⟨.coin,.addr a,false⟩),
      ("coinB",⟨.coin,.addr b,false⟩),("coinC",⟨.coin,.addr c,false⟩)]
    fresh bindings scale
    unless factor.kind == .nat do throw "expected Nat scale"
    return (["reserve","accrued"],(scale,factor) :: bindings,rest)
  | _,_ => throw "expected a certified token schema with matching link count"

/-- Parse the contract after the deployment block and specialize its links.
    Builds an ordinary Contract, independently of all compiled pool models. -/
def parseWithRate (raw addresses : List Nat) : Except String (Contract × Option Nat) := do
  let "contract" :: name :: "{" :: "guard" :: "transient" :: ts ← tokens raw
    | throw "expected a pool contract with guard transient"
  fresh [] name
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
  let (xs,addrs,env,ts) ← state 16 base ts
  let (is,ts) ← invariants env 16 ts
  let (es,ts) ← events 16 ts
  let ms ← methods env 32 [] ts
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

end FormalEVM.DSL.PoolSource
