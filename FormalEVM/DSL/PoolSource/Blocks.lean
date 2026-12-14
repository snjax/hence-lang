import FormalEVM.DSL.PoolSource.Expressions
import FormalEVM.DSL.Examples.Interfaces

namespace FormalEVM.DSL.PoolSource

private def items {α : Type} (one : Tokens → Except String (α × Tokens)) :
    Nat → Tokens → Except String (List α × Tokens)
  | 0, _ => .error "too many arguments"
  | n+1, ts => do
    let (v, sep :: more) ← one ts | throw "unterminated list"
    if sep == ")" then return ([v], more)
    unless sep == "," do throw "expected , or )"
    let (vs, rest) ← items one n more
    return (v :: vs, rest)

def arguments {α : Type} (one : Tokens → Except String (α × Tokens)) :
    Tokens → Except String (List α × Tokens)
  | "(" :: ")" :: ts => .ok ([],ts)
  | "(" :: ts => items one 16 ts
  | _ => .error "expected ("

structure Param where
  name : String
  kind : Kind
  storage : Bool

def parameter : Tokens → Except String (Param × Tokens)
  | x :: ":" :: "Nat" :: ts => .ok (⟨x,.nat,false⟩,ts)
  | x :: ":" :: "Provider" :: ts => .ok (⟨x,.account,false⟩,ts)
  | x :: ":" :: "Coin" :: ts => .ok (⟨x,.coin,false⟩,ts)
  | x :: ":" :: "Asset" :: ts => .ok (⟨x,.asset,false⟩,ts)
  | x :: ":" :: "storage" :: "Nat" :: ts => .ok (⟨x,.nat,true⟩,ts)
  | _ => .error "expected parameter name and type"

def parameters (base : Bindings) (ps : List Param) (internal : Bool) : Except String Bindings := do
  let mut env := base
  for p in ps, i in [0:ps.length] do
    fresh env p.name
    if p.kind == .coin && (base.lookup "coinA").isNone then throw "no Coin in this pool"
    if (p.kind == .asset || p.kind == .account) && (base.lookup "assetA").isNone then
      throw "no Provider or Asset in this pool"
    unless internal || (!p.storage && p.kind != .asset) do throw "internal parameter"
    env := (p.name, ⟨p.kind,.arg i,p.storage⟩) :: env
  return env

structure Transition where
  name : String
  params : List Param
  body : Tokens

structure Invocation where
  args : List Value
  bindings : Bindings
  body : Tokens
  earlier : List Transition
  rest : Tokens

/-- A transition can see globals and earlier definitions, never locals of
    its caller. Storage parameters require distinct named scalar slots. -/
def instantiate (base env : Bindings) (defs : List Transition) (fn : String)
    (ts : Tokens) : Except String Invocation := do
  let tr :: earlier := defs.dropWhile (·.name != fn) | throw ("unknown transition " ++ fn)
  let (args,rest) ← arguments (atom env) ts
  unless args.length == tr.params.length do throw "wrong transition arity"
  let mut inner := base
  let mut slots := []
  for v in args, p in tr.params do
    unless v.kind == p.kind do throw ("wrong argument type for " ++ p.name)
    if p.storage then
      unless v.writable && (match v.expr with | .scalar _ | .arg _ => true | _ => false) do
        throw "expected a scalar storage location"
      if slots.contains v.expr then throw "storage parameters must refer to different slots"
      slots := v.expr :: slots
    inner := (p.name, {v with writable := p.storage}) :: inner
  return ⟨args,inner,tr.body,earlier,rest⟩

structure Block where
  rules : List Rule
  result : Option Value
  calls : Nat
  rest : Tokens

private def bindLocal (env : Bindings) (x : String) (v : Value) : Except String Bindings := do
  fresh env x
  return (x,{v with writable := false}) :: env

private def interaction (env : Bindings) (target method : String) (ts : Tokens) :
    Except String (Interaction × Tokens) := do
  let asset ← resolve env target
  unless asset.kind == .asset || asset.kind == .coin do throw "expected a certified token endpoint"
  let some sig := Examples.TokenABI.select? method .bool | throw "expected a boolean TokenABI method"
  let (args,rest) ← arguments (atom env) ts
  unless sig.inputs == args.map (·.kind.wire) do throw "wrong TokenABI arguments"
  return (⟨asset.expr,sig,args.map (·.expr),.certified "Token",.closed⟩,rest)

private def write (env : Bindings) (ts : Tokens) : Except String (Clause × Tokens) := do
  let (place,op :: more) ← atom env ts | throw "expected assignment"
  unless place.writable do throw "cannot write to a value"
  if place.kind == .address then
    let (v,rest) ← value env more
    unless op == "=" && v.kind.wire == .address do throw "expected address assignment"
    return (.write place.expr (.assign v.expr),rest)
  if let "=" :: "?" :: rest := op :: more then return (.write place.expr .unknown,rest)
  let (v,rest) ← value env more
  let n ← v.nat
  let change ← match op with
    | "=" => pure (Change.assign n)
    | "+=" => pure (.credit n)
    | "-=" => pure (.debit n)
    | _ => throw "expected =, += or -="
  return (.write place.expr change,rest)

private def simple (arity : Nat) (env : Bindings) (calls : Nat) (ts : Tokens) :
    Except String (List Rule × Bindings × Nat × Tokens) := do
  match ts with
  | "require" :: "call" :: target :: "." :: method :: more =>
    let (i,rest) ← interaction env target method more
    return ([⟨[],.call i⟩,⟨[],.require (.response calls) none⟩],env,calls+1,rest)
  | "require" :: more =>
    let (test,rest) ← condition env more
    let rest := match rest with | "&&" :: ts => "require" :: ts | _ => rest
    return ([⟨[],.require test none⟩],env,calls,rest)
  | "emit" :: name :: more =>
    let (args,rest) ← arguments (value env) more
    let event : Notice := ⟨name,args.map (·.kind.wire),args.map (·.expr)⟩
    return ([⟨[],.emit event⟩],env,calls,rest)
  | "let" :: x :: "=" :: more =>
    let (v,rest) ← localValue arity env more
    return ([⟨[],.check v.expr⟩],← bindLocal env x v,calls,rest)
  | _ =>
    let (w,rest) ← write env ts
    return ([⟨[],w⟩],env,calls,rest)

private def invocation : Tokens → Option (Option String × String × Tokens)
  | "let" :: x :: "=" :: fn :: "(" :: ts =>
    if fn == "Provider" then none else some (some x,fn,"(" :: ts)
  | fn :: "(" :: ts => some (none,fn,"(" :: ts)
  | _ => none

/-- Argument checks and result checks retain the definedness obligations of
    partial arithmetic even if inlining makes a value otherwise unused. -/
def block (base : Bindings) (arity : Nat) : Nat → Bindings → List Transition → Nat → Tokens →
    Except String Block
  | 0, _, _, _, _ => .error "transition nesting limit"
  | _+1, _, _, calls, "}" :: ts => .ok ⟨[],none,calls,ts⟩
  | _+1, env, _, calls, "return" :: ts => do
    let (v,"}" :: rest) ← value env ts | throw "expected } after return"
    return ⟨[],some v,calls,rest⟩
  | n+1, env, defs, calls, ts => do
    let (rules,env,calls,rest) ← match invocation ts with
      | none => simple arity env calls ts
      | some (dst,fn,ts) => do
        let i ← instantiate base env defs fn ts
        let b ← block base arity n i.bindings i.earlier calls i.body
        let outer ← match dst,b.result with
          | none,_ => pure env
          | some x,some v => bindLocal env x v
          | some _,none => throw ("no result from " ++ fn)
        let checks := fun vs : List Value => vs.map (fun v => Rule.mk [] (.check v.expr))
        pure (checks i.args ++ b.rules ++ checks b.result.toList,outer,b.calls,i.rest)
    let b ← block base arity n env defs calls rest
    let all := rules ++ b.rules
    unless all.length ≤ 128 do throw "expanded transition exceeds 128 clauses"
    return {b with rules := all}

end FormalEVM.DSL.PoolSource
