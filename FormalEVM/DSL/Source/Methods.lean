import FormalEVM.DSL.Source.Blocks

namespace FormalEVM.DSL.Source

private def component : Tokens → Except String ((Ty × Bool) × Tokens)
  | "indexed" :: "address" :: ts => .ok ((.address,true),ts)
  | "address" :: ts => .ok ((.address,false),ts)
  | "indexed" :: "Nat" :: ts => .ok ((.uint,true),ts)
  | "Nat" :: ts => .ok ((.uint,false),ts)
  | "indexed" :: "bool" :: ts => .ok ((.bool,true),ts)
  | "bool" :: ts => .ok ((.bool,false),ts)
  | _ => .error "expected event argument type"

def events : Nat → Tokens → Except String (List Event × Tokens)
  | 0, _ => .error "too many events"
  | n+1, "event" :: name :: ts => do
    fresh {} [] name
    let (args,more) ← arguments component ts
    let (es,rest) ← events n more
    return (⟨name,args.map Prod.fst,args.map Prod.snd⟩ :: es,rest)
  | _, ts => .ok ([],ts)

def invariant (types : Catalog) (env : Bindings) : Tokens → Except String (Invariant × Tokens)
  | "sum" :: "(" :: owner :: "." :: field :: ")" :: "=" :: ts => do
    unless ((types.entities.lookup owner).getD []).contains field do
      throw ("unknown field " ++ owner ++ "." ++ field)
    let (rhs,rest) ← value types env ts
    return (.sum field (← rhs.nat),rest)
  | ts => do
    let (p,rest) ← condition types env ts
    return (.holds p,rest)

def invariants (types : Catalog) (env : Bindings) : Nat → Tokens → Except String (List Invariant × Tokens)
  | 0, _ => .error "too many invariants"
  | n+1, "invariant" :: ts => do
    let (inv,more) ← invariant types env ts
    let (is,rest) ← invariants types env n more
    return (inv :: is,rest)
  | _, ts => .ok ([],ts)

private def names (types : Catalog) : Nat → Bindings → Tokens →
    Except String (List String × Kind × Tokens)
  | 0, _, _ => .error "too many state variables"
  | n+1, env, name :: sep :: more => do
    fresh types env name
    match sep,more with
    | ",",_ =>
      let (xs,k,rest) ← names types n ((name,⟨.nat,.scalar name,true⟩) :: env) more
      return (name :: xs,k,rest)
    | ":", "Nat" :: rest => return ([name],.nat,rest)
    | ":", "address" :: rest => return ([name],.address,rest)
    | ":", "bytes32" :: rest => return ([name],.bytes32,rest)
    | ":", t :: rest =>
      unless (types.endpoints.lookup t).isSome do throw ("unknown state type " ++ t)
      return ([name],.entity t,rest)
    | _,_ => throw "expected state type"
  | _,_,_ => .error "expected a state declaration"

def state (types : Catalog) : Nat → Bindings → Tokens →
    Except String (List String × List String × Bindings × Tokens)
  | 0, _, _ => .error "too many state declarations"
  | n+1, env, "state" :: ts => do
    let (vars,k,ts) ← names types (ts.length+1) env ts
    let new : Bindings := vars.map fun name => (name,⟨k,.scalar name,true⟩)
    let (xs,addrs,env,rest) ← state types n (new ++ env) ts
    if k.wire == .address then return (xs,vars ++ addrs,env,rest)
    return (vars ++ xs,addrs,env,rest)
  | _, env, ts => .ok ([],[],env,ts)

private def body (types : Catalog) (arity : Nat) (base env : Bindings) (defs : List Transition) (view : Bool)
    (ts : Tokens) : Except String Block := do
  match view,ts with
  | true, "=" :: more =>
    let (v,rest) ← value types env more
    return ⟨[],some v,0,rest⟩
  | _, "{" :: more => block types base arity 64 env defs 0 more
  | false, "=" :: fn :: more =>
    let i ← instantiate types base env defs fn more
    let b ← block types base arity 64 i.bindings i.earlier 0 i.body
    return {b with rest := i.rest}
  | _,_ => throw "expected an external method body"

private def method (types : Catalog) (transient : Bool) (base : Bindings) (defs : List Transition) (ts : Tokens) :
    Except String ((Method × Bool) × Tokens) := do
  let (mutability,ts) := match ts with
    | "view" :: more => (Mutability.view,more)
    | "pure" :: more => (Mutability.pure,more)
    | _ => (Mutability.nonpayable,ts)
  let name :: ts := ts | throw "expected an external method name"
  fresh types base name
  let (ps,more) ← arguments (parameter types) ts
  let env ← parameters types base ps false
  let b ← body types ps.length base env defs (mutability != .nonpayable) more
  let (ty,result) := match b.result with
    | some v => (v.kind.wire,v.expr)
    | none => (Ty.unit,Expr.lit 0)
  let sig : Signature := ⟨name,ps.map (·.kind.wire),ty,mutability⟩
  let rules := if transient then guardCalls b.rules else b.rules
  return ((⟨sig,rules,result⟩,b.result.any (·.kind == .bytes32)),b.rest)

def methodTable (types : Catalog) (transient : Bool) (base : Bindings) : Nat → List Transition → Tokens →
    Except String (List (Method × Bool) × List Transition)
  | 0, _, _ => .error "too many methods"
  | _, defs, ["}"] => .ok ([],defs)
  | n+1, defs, "transition" :: name :: ts => do
    fresh types base name
    if defs.any (·.name == name) then throw "duplicate transition"
    let (ps,"{" :: more) ← arguments (parameter types) ts | throw "expected transition body"
    let env ← parameters types base ps true
    let b ← block types base ps.length 64 env defs 0 more
    let tr : Transition := ⟨name,ps,more.take (more.length - b.rest.length)⟩
    methodTable types transient base n (tr :: defs) b.rest
  | n+1, defs, "external" :: ts => do
    let (m,rest) ← method types transient base defs ts
    let (ms,defs) ← methodTable types transient base n defs rest
    return (m :: ms,defs)
  | _, _, _ => .error "expected a transition, external method or end of contract"

def methods (types : Catalog) (transient : Bool) (base : Bindings) (fuel : Nat)
    (defs : List Transition) (ts : Tokens) : Except String (List (Method × Bool)) :=
  Prod.fst <$> methodTable types transient base fuel defs ts

/-- Profiles without nominal bytes32 outputs must not silently erase them. -/
def plainMethods (types : Catalog) (transient : Bool) (base : Bindings) (fuel : Nat) (ts : Tokens) :
    Except String (List Method) := do
  let ms ← methods types transient base fuel [] ts
  if ms.any Prod.snd then throw "bytes32 result unsupported by this profile"
  return ms.map Prod.fst

end FormalEVM.DSL.Source
