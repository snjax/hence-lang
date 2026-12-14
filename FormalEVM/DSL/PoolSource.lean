import FormalEVM.DSL.PoolSource.Blocks

/- A closed parser for two-asset pool contracts. No application macros or
   Lean commands are elaborated from the user's file. The deploy block is
   separately interpreted by PoolPlan, which proves the link addresses. -/
namespace FormalEVM.DSL.PoolSource

private def component : Tokens → Except String ((Ty × Bool) × Tokens)
  | "indexed" :: "address" :: ts => .ok ((.address,true),ts)
  | "address" :: ts => .ok ((.address,false),ts)
  | "indexed" :: "Nat" :: ts => .ok ((.uint,true),ts)
  | "Nat" :: ts => .ok ((.uint,false),ts)
  | _ => .error "expected event argument type"

private def events : Nat → Tokens → Except String (List Event × Tokens)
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

private def state : Nat → Bindings → Tokens → Except String (List String × Bindings × Tokens)
  | 0, _, _ => .error "too many state declarations"
  | n+1, env, "state" :: name :: ts => do
    fresh env name
    let more ← match ts with
      | "," :: rest => pure ("state" :: rest)
      | ":" :: "Nat" :: rest => pure rest
      | _ => throw "expected state variable of type Nat"
    let (xs,env,rest) ← state n ((name,⟨.nat,.scalar name,true⟩) :: env) more
    return (name :: xs,env,rest)
  | _, env, ts => .ok ([],env,ts)

private def body (base env : Bindings) (defs : List Transition) (view : Bool)
    (ts : Tokens) : Except String Block := do
  match view,ts with
  | true, "=" :: more =>
    let (v,rest) ← value env more
    return ⟨[],some v,0,rest⟩
  | false, "{" :: more => block base 64 env defs 0 more
  | false, "=" :: fn :: more =>
    let i ← instantiate base env defs fn more
    let b ← block base 64 i.bindings i.earlier 0 i.body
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
  let b ← body base env defs view more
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
    let b ← block base 64 env defs 0 more
    let tr : Transition := ⟨name,ps,more.take (more.length - b.rest.length)⟩
    methods base n (tr :: defs) b.rest
  | n+1, defs, "external" :: ts => do
    let (m,rest) ← method base defs ts
    return m :: (← methods base n defs rest)
  | _, _, _ => .error "expected a transition, external method or end of contract"

private def links (addresses : List Nat) : Except String Bindings := do
  let [pool,a,b] := addresses | throw "expected pool, assetA and assetB"
  unless addresses.all (fun n => 10 < n && n < 2^160) && decide addresses.Nodup do
    throw "pool needs three distinct nonzero addresses outside Cancun precompiles"
  return [("pool",⟨.address,.addr pool,false⟩),("assetA",⟨.asset,.addr a,false⟩),
          ("assetB",⟨.asset,.addr b,false⟩)]

/-- Parse the contract after the deployment block and specialize its links.
    Builds an ordinary Contract, independently of all compiled pool models. -/
def parse (raw addresses : List Nat) : Except String Contract := do
  let "contract" :: name :: "{" :: "guard" :: "transient" ::
      "endpoint" :: "Asset" :: "using" :: "TokenABI" :: "certified" :: "Token" ::
      "links" :: "distinct" :: "{" :: "pool" :: ":" :: "address" ::
      "assetA" :: ":" :: "Asset" :: "assetB" :: ":" :: "Asset" :: "}" ::
      "entity" :: "Provider" :: "(" :: "owner" :: ":" :: "address" :: ")" ::
      "{" :: "units" :: ":" :: "Nat" :: "}" :: ts ← tokens raw
    | throw "expected guarded pool with two certified Token endpoints and Provider.units"
  fresh [] name
  let (xs,env,ts) ← state 16 (← links addresses) ts
  let (is,ts) ← invariants env 16 ts
  let (es,ts) ← events 16 ts
  let ms ← methods env 32 [] ts
  let c : Contract :=
    {name,scalars := xs,fields := ["units"],invariants := is,
     events := es,methods := ms,transient := true}
  unless c.valid do throw "invalid pool methods, invariants or ABI"
  return c

/-- The execution theorem uses the very same AST as the entire source,
    including internal transitions, state, calls, guard, events and views. -/
structure Translation (raw addresses : List Nat) (c : Contract) : Prop where
  decoded : (parse raw addresses).toOption = some c

end FormalEVM.DSL.PoolSource
