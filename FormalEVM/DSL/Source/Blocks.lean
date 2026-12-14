import FormalEVM.DSL.Source.Expressions

namespace FormalEVM.DSL.Source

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

def kind (types : Catalog) (name : String) : Except String Kind := do
  if name == "Nat" then return .nat
  if name == "address" then return .address
  if name == "bool" then return .bool
  unless (types.entities.lookup name).isSome do throw ("unknown parameter type " ++ name)
  return .entity name

def parameter (types : Catalog) : Tokens → Except String (Param × Tokens)
  | x :: ":" :: "storage" :: "Nat" :: ts => .ok (⟨x,.nat,true⟩,ts)
  | x :: ":" :: ty :: ts => do return (⟨x,← kind types ty,false⟩,ts)
  | _ => .error "expected parameter name and type"

def parameters (types : Catalog) (base : Bindings) (ps : List Param) (internal : Bool) :
    Except String Bindings := do
  let mut env := base
  for p in ps, i in [0:ps.length] do
    fresh types env p.name
    unless internal do
      if p.storage then throw "internal storage parameter"
      if let .entity name := p.kind then
        if (types.entities.lookup name) == some [] then throw "internal linked endpoint"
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
def instantiate (types : Catalog) (base env : Bindings) (defs : List Transition) (fn : String)
    (ts : Tokens) : Except String Invocation := do
  let tr :: earlier := defs.dropWhile (·.name != fn) | throw ("unknown transition " ++ fn)
  let (args,rest) ← arguments (atom types env) ts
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

private def bindLocal (types : Catalog) (env : Bindings) (x : String) (v : Value) : Except String Bindings := do
  fresh types env x
  return (x,{v with writable := false}) :: env

private def interaction (types : Catalog) (env : Bindings) (target method : String) (output : Ty)
    (ts : Tokens) : Except String (Interaction × Tokens) := do
  let asset ← resolve env target
  let .entity name := asset.kind | throw "expected a linked endpoint"
  let some (api,dep) := types.endpoints.lookup name | throw ("not an endpoint " ++ name)
  let some sig := api.select? method output | throw ("unknown method or result " ++ method)
  let (args,rest) ← arguments (atom types env) ts
  if args.any (·.kind == .bytes32) then throw "bytes32 call argument"
  unless sig.inputs == args.map (·.kind.wire) do throw ("wrong arguments to " ++ method)
  return (⟨asset.expr,sig,args.map (·.expr),dep,.closed⟩,rest)

private def reason (types : Catalog) (env : Bindings) :
    Tokens → Except String (Option Notice × Tokens)
  | "else" :: name :: args => do
    let (vs,rest) ← arguments (value types env) args
    if vs.any (·.kind == .bytes32) then throw "bytes32 error argument"
    return (some ⟨name,vs.map (·.kind.wire),vs.map (·.expr)⟩,rest)
  | ts => .ok (none,ts)

private def write (types : Catalog) (env : Bindings) (ts : Tokens) : Except String (Clause × Tokens) := do
  let (place,op :: more) ← atom types env ts | throw "expected assignment"
  unless place.writable do throw "cannot write to a value"
  if place.kind == .bytes32 then
    let (v,rest) ← value types env more
    unless op == "=" && v.kind == .bytes32 do throw "expected bytes32 assignment"
    return (.write place.expr (.assign v.expr),rest)
  if place.kind.wire == .address then
    let (v,rest) ← value types env more
    unless op == "=" && v.kind.wire == .address do throw "expected address assignment"
    return (.write place.expr (.assign v.expr),rest)
  if let "=" :: "?" :: rest := op :: more then return (.write place.expr .unknown,rest)
  let (v,rest) ← value types env more
  let n ← v.nat
  let change ← match op with
    | "=" => pure (Change.assign n)
    | "+=" => pure (.credit n)
    | "-=" => pure (.debit n)
    | _ => throw "expected =, += or -="
  return (.write place.expr change,rest)

def simple (types : Catalog) (arity : Nat) (env : Bindings) (calls : Nat) (ts : Tokens) :
    Except String (List Rule × Bindings × Nat × Tokens) := do
  match ts with
  | "let" :: x :: ":" :: ty :: "=" :: "call" :: target :: "." :: method :: more =>
    let k ← kind types ty
    unless k == .nat || k == .address || k == .bool do throw "expected a scalar call result"
    let (i,rest) ← interaction types env target method k.wire more
    let env ← bindLocal types env x ⟨k,.response calls,false⟩
    return ([⟨[],.call i⟩],env,calls+1,rest)
  | "require" :: "call" :: target :: "." :: method :: more =>
    let (i,rest) ← interaction types env target method .bool more
    let (why,rest) ← reason types env rest
    return ([⟨[],.call i⟩,⟨[],.require (.response calls) why⟩],env,calls+1,rest)
  | "require" :: more =>
    let (test,rest) ← condition types env more
    let (why,rest) ← reason types env rest
    let rest := match rest with | "&&" :: ts => "require" :: ts | _ => rest
    return ([⟨[],.require test why⟩],env,calls,rest)
  | "emit" :: name :: more =>
    let (args,rest) ← arguments (value types env) more
    if args.any (·.kind == .bytes32) then throw "bytes32 event argument"
    let event : Notice := ⟨name,args.map (·.kind.wire),args.map (·.expr)⟩
    return ([⟨[],.emit event⟩],env,calls,rest)
  | "let" :: x :: "=" :: more =>
    let (v,rest) ← localValue arity types env more
    return ([⟨[],.check v.expr⟩],← bindLocal types env x v,calls,rest)
  | _ =>
    let (w,rest) ← write types env ts
    return ([⟨[],w⟩],env,calls,rest)

private def invocation (defs : List Transition) : Tokens → Option (Option String × String × Tokens)
  | "let" :: x :: "=" :: fn :: "(" :: ts =>
    if defs.any (·.name == fn) then some (some x,fn,"(" :: ts) else none
  | fn :: "(" :: ts =>
    if defs.any (·.name == fn) then some (none,fn,"(" :: ts) else none
  | _ => none

/-- Argument checks and result checks retain the definedness obligations of
    partial arithmetic even if inlining makes a value otherwise unused. -/
def block (types : Catalog) (base : Bindings) (arity : Nat) : Nat → Bindings → List Transition → Nat → Tokens →
    Except String Block
  | 0, _, _, _, _ => .error "transition nesting limit"
  | _+1, _, _, calls, "}" :: ts => .ok ⟨[],none,calls,ts⟩
  | _+1, env, _, calls, "return" :: ts => do
    let (v,"}" :: rest) ← value types env ts | throw "expected } after return"
    return ⟨[],some v,calls,rest⟩
  | n+1, env, defs, calls, "if" :: ts => do
    let (test,"{" :: more) ← condition types env ts | throw "expected if condition { ... }"
    let inner ← block types base arity n env defs calls more
    unless inner.result.isNone && inner.calls == calls do throw "conditional return or interaction"
    let tail ← block types base arity n env defs calls inner.rest
    let rules := inner.rules.map (fun r => {r with guards := test :: r.guards}) ++ tail.rules
    unless rules.length ≤ 128 do throw "expanded transition exceeds 128 clauses"
    return {tail with rules}
  | n+1, env, defs, calls, ts => do
    let (rules,env,calls,rest) ← match invocation defs ts with
      | none => simple types arity env calls ts
      | some (dst,fn,ts) => do
        let i ← instantiate types base env defs fn ts
        let b ← block types base arity n i.bindings i.earlier calls i.body
        let outer ← match dst,b.result with
          | none,_ => pure env
          | some x,some v => bindLocal types env x v
          | some _,none => throw ("no result from " ++ fn)
        let checks := fun vs : List Value => vs.map (fun v => Rule.mk [] (.check v.expr))
        pure (checks i.args ++ b.rules ++ checks b.result.toList,outer,b.calls,i.rest)
    let b ← block types base arity n env defs calls rest
    let all := rules ++ b.rules
    unless all.length ≤ 128 do throw "expanded transition exceeds 128 clauses"
    return {b with rules := all}

end FormalEVM.DSL.Source
