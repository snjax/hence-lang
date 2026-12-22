import Hence.DSL.Source.Round
import Hence.DSL.Width

namespace Hence.DSL.Source

structure Param where
  name : String
  kind : Kind
  storage : Bool

def kind (types : Catalog) (name : String) : Except String Kind := do
  if name == "UInt" then return .nat
  if name == "address" then return .address
  if name == "bool" then return .bool
  unless (types.entities.lookup name).isSome do throw ("unknown parameter type " ++ name)
  return .entity name

def parameter (types : Catalog) : Tokens → Except String (Param × Tokens)
  | x :: ":" :: "storage" :: "UInt" :: ts => .ok (⟨x,.nat,true⟩,ts)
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
def instantiateP (types : Catalog) (base env : Bindings) (defs : List Transition) (fn : String)
    (ts : Tokens) (forward : List Value := []) : Parsing Invocation := do
  Work.step
  let tr :: earlier := defs.dropWhile (·.name != fn) | throw ("unknown transition " ++ fn)
  let (args,rest) ← argumentsM (valueP types env) ts
  let args := args ++ forward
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

def Invocation.checked (i : Invocation) (b : Block) : List Rule :=
  let checks := fun vs : List Value => vs.map (fun v => Rule.mk [] (.check v.expr))
  checks i.args ++ b.rules ++ checks b.result.toList

private def bindLocal (types : Catalog) (env : Bindings) (x : String) (v : Value) : Except String Bindings := do
  fresh types env x
  return (x,{v with writable := false}) :: env

private def interaction (types : Catalog) (env : Bindings) (target method : String) (output : Ty)
    (ts : Tokens) : Parsing (Interaction × Tokens) := do
  let asset ← resolve env target
  let .entity name := asset.kind | throw "expected a linked endpoint"
  let some (api,dep) := types.endpoints.lookup name | throw ("not an endpoint " ++ name)
  let some sig := api.select? method output | throw ("unknown method or result " ++ method)
  let (args,rest) ← argumentsM (valueP types env) ts
  if args.any (·.kind == .bytes32) then throw "bytes32 call argument"
  unless sig.inputs == args.map (·.kind.wire) do throw ("wrong arguments to " ++ method)
  return (⟨asset.expr,sig,args.map (·.expr),dep,.closed⟩,rest)

private def reason (types : Catalog) (env : Bindings) :
    Tokens → Parsing (Option Notice × Tokens)
  | "else" :: name :: args => do
    let (vs,rest) ← argumentsM (valueP types env) args
    if vs.any (·.kind == .bytes32) then throw "bytes32 error argument"
    return (some ⟨name,vs.map (·.kind.wire),vs.map (·.expr)⟩,rest)
  | ts => pure (none,ts)

private def amount (types : Catalog) (env : Bindings) (op : String) (more : Tokens) :
    Parsing (Change × Expr × Tokens) := do
  let (v,rest) ← valueP types env more
  let n ← v.nat
  let change ← match op with
    | "=" => pure (Change.assign n)
    | "+=" => pure (.credit n)
    | "-=" => pure (.debit n)
    | _ => throw "expected =, += or -="
  return (change,n,rest)

/-- Prefix guards are disjoint, evaluated on entry like all other rules.
    On the last branch an address outside the domain fails before the write,
    including a write of zero. Static columns need no runtime test. -/
private def columnWrite (types : Catalog) (env : Bindings) (x field : String) (ts : Tokens) :
    Parsing (List Rule × Tokens) := do
  let (c,op :: more) ← column types env x field ts | throw "expected indexed assignment"
  let (effect,n,rest) ← amount types env op more
  if let .addr key := c.index then return ([⟨[],.write (c.atKey key) effect⟩],rest)
  let mut guards := []
  let mut rules := []
  for key in c.keys do
    let test := Expr.eq c.index (.addr key)
    let write := Clause.write (c.atKey key) effect
    if some key == c.keys.getLast? then
      rules := rules ++ [Rule.mk guards (.require test none),Rule.mk guards write]
    else
      rules := rules ++ [Rule.mk (guards ++ [test]) write]
      guards := guards ++ [Expr.ne c.index (.addr key)]
  for r in rules do
    Work.step
    for test in r.guards do Work.expression test
    Work.expression n
  return (rules,rest)

private def write (types : Catalog) (env : Bindings) (ts : Tokens) : Parsing (Clause × Tokens) := do
  let (place,op :: more) ← atom types env ts | throw "expected assignment"
  unless place.writable do throw "cannot write to a value"
  if place.kind == .bool then
    let (v,rest) ← valueP types env more
    unless op == "=" && v.kind == .bool do throw "expected bool assignment"
    return (.write place.expr (.assign v.expr),rest)
  if place.kind == .bytes32 then
    let (v,rest) ← valueP types env more
    unless op == "=" && v.kind == .bytes32 do throw "expected bytes32 assignment"
    return (.write place.expr (.assign v.expr),rest)
  if place.kind.wire == .address then
    let (v,rest) ← valueP types env more
    unless op == "=" && v.kind.wire == .address do throw "expected address assignment"
    return (.write place.expr (.assign v.expr),rest)
  if let "=" :: "?" :: rest := op :: more then return (.write place.expr .unknown,rest)
  let (change,_,rest) ← amount types env op more
  return (.write place.expr change,rest)

/-- In `x = ? { ... }` only x is a candidate result. Every other scalar
    name denotes the same entry expression as in the enclosing scope. -/
private def constraints (types : Catalog) (inner : Bindings) (target : Expr)
    (caps : List Expr) : Nat → Tokens → Parsing (List Rule × Tokens)
  | 0, _ => throw "too many conditions for one unknown"
  | n+1, ts => do
    let (test,rest) ← conditionP types inner ts
    for cap in caps do Work.expression cap
    let rule : Rule := ⟨[], .write target (.constrain caps test)⟩
    match rest with
    | "}" :: more => return ([rule],more)
    | "&&" :: more =>
      let (others,tail) ← constraints types inner target caps n more
      return (rule :: others,tail)
    | _ => throw "expected && or } after unknown condition"

/-- `require fits(uintN, x, y)` expands to the same ordered guards as
    `require x < 2^N && y < 2^N`. The operands stay mathematical Nat values. -/
private def requirements (types : Catalog) (env : Bindings) (ts : Tokens) :
    Parsing (List Expr × Tokens) := do
  if let "fits" :: "(" :: args := ts then
    -- Existing user-defined calls named fits retain their normal grammar.
    if (types.formulas.lookup "fits").isNone && (types.relations.lookup "fits").isNone &&
        (types.entities.lookup "fits").isNone then
      let ty :: "," :: more := args | throw "expected fits(uintN, expression, ...)"
      let some bits := unsignedWidth? ty
        | throw "fits expects uint8 through uint256 in multiples of 8"
      let (vs,rest) ← argumentsM (valueP types env) ("(" :: more)
      if vs.isEmpty then throw "fits needs at least one UInt expression"
      let bound := Expr.lit (2^bits)
      for _ in vs.drop 1 do Work.step
      let tests ← vs.mapM fun v => do
        Work.expression bound
        return Expr.lt (← v.nat) bound
      return (tests,rest)
  let (test,rest) ← conditionP types env ts
  return ([test],rest)

/-- Keep the short-circuit order. A trailing error belongs to all terms
    in the conjunction, as in the Lean contract macro. -/
def requireChain (types : Catalog) (env : Bindings) :
    Nat → Tokens → Parsing (List Expr × Tokens)
  | 0, _ => throw "require exceeds 128 conditions"
  | fuel+1, ts => do
    let (tests,rest) ← requirements types env ts
    match rest with
    | "&&" :: "call" :: _ => return (tests,rest)
    | "&&" :: more =>
      Work.step
      let (tail,rest) ← requireChain types env fuel more
      unless tests.length + tail.length ≤ 128 do throw "require exceeds 128 conditions"
      return (tests ++ tail, rest)
    | _ => return (tests,rest)

def simpleP (types : Catalog) (arity : Nat) (env : Bindings) (calls : Nat) (ts : Tokens) :
    Parsing (List Rule × Bindings × Nat × Tokens) := do
  if let name :: "=" :: op :: "?" :: rest := ts then
    if op == "min" || op == "max" then
      unless types.ratioMinimum do throw "expected a method invariant before min ? or max ?"
      unless op == "min" do throw "a nondecreasing ratio requires a numerator field = min ?"
      let ⟨.nat,.scalar k,true⟩ ← resolve env name | throw "expected a writable UInt field"
      return ([⟨[],.write (.scalar k) .unknown⟩],env,calls,rest)
  match ts with
  | "invariant" :: more =>
    let (rules,rest) ← Round.extremumP types env more
    return (rules,env,calls,rest)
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
    let (tests,rest) ← requireChain types env 128 more
    let (why,rest) ← reason types env rest
    if let some error := why then
      for _ in tests.drop 1 do
        for arg in error.args do Work.expression arg
    let rest := match rest with | "&&" :: ts => "require" :: ts | _ => rest
    return (tests.map (fun test => ⟨[],.require test why⟩),env,calls,rest)
  | "emit" :: name :: more =>
    let (args,rest) ← argumentsM (valueP types env) more
    if args.any (·.kind == .bytes32) then throw "bytes32 event argument"
    let event : Notice := ⟨name,args.map (·.kind.wire),args.map (·.expr)⟩
    return ([⟨[],.emit event⟩],env,calls,rest)
  | "let" :: x :: "=" :: "?" :: "{" :: more =>
    let (rules,inner,rest) ← Round.localP types env x more
    return (rules,inner,calls,rest)
  | "let" :: x :: "=" :: op :: "?" :: "{" :: more =>
    let (rules,inner,rest) ← Round.chooseP types arity env x op more
    return (rules,inner,calls,rest)
  | "let" :: x :: "=" :: more =>
    let (v,rest) ← localValueP arity types env more
    return ([⟨[],.check v.expr⟩],← bindLocal types env x v,calls,rest)
  | x :: "." :: field :: "[" :: more =>
    let (rules,rest) ← columnWrite types env x field more
    return (rules,env,calls,rest)
  | _ =>
    let (w,rest) ← write types env ts
    if let (.write place .unknown, "{" :: more) := (w,rest) then
      let name :: "=" :: "?" :: _ := ts | throw "expected a scalar unknown"
      let .nat := (← resolve env name).kind | throw "expected a UInt unknown"
      let ids := more.takeWhile (· != "}")
      let captures := env.filter (fun (k,v) => k != name && v.kind == .nat && ids.contains k)
      unless captures.length ≤ 64 do throw "too many captures in unknown condition"
      let inner : Bindings := (name,⟨.nat,.arg 0,false⟩) ::
        captures.zipIdx.map (fun ((k,_),i) => (k,⟨.nat,.arg (i+1),false⟩))
      let (rules,tail) ← constraints types inner place (captures.map (·.2.expr)) 16 more
      return (⟨[],w⟩ :: rules,env,calls,tail)
    return ([⟨[],w⟩],env,calls,rest)

private def invocation (defs : List Transition) : Tokens → Option (Option String × String × Tokens)
  | "let" :: x :: "=" :: fn :: "(" :: ts =>
    if defs.any (·.name == fn) then some (some x,fn,"(" :: ts) else none
  | fn :: "(" :: ts =>
    if defs.any (·.name == fn) then some (none,fn,"(" :: ts) else none
  | _ => none

/-- Argument checks and result checks retain the definedness obligations of
    partial arithmetic even if inlining makes a value otherwise unused. -/
def blockP (types : Catalog) (base : Bindings) (arity : Nat) : Nat → Bindings → List Transition → Nat → Tokens →
    Parsing Block
  | 0, _, _, _, _ => throw "transition nesting limit"
  | _+1, _, _, calls, "}" :: ts => pure ⟨[],none,calls,ts⟩
  | _+1, env, _, calls, "return" :: ts => do
    let (v,"}" :: rest) ← valueP types env ts | throw "expected } after return"
    return ⟨[],some v,calls,rest⟩
  | n+1, env, defs, calls, "if" :: ts => do
    let (test,"{" :: more) ← conditionP types env ts | throw "expected if condition { ... }"
    let inner ← blockP types base arity n env defs calls more
    unless inner.result.isNone && inner.calls == calls do throw "conditional return or interaction"
    let tail ← blockP types base arity n env defs calls inner.rest
    for _ in inner.rules do Work.expression test
    let rules := inner.rules.map (fun r => {r with guards := test :: r.guards}) ++ tail.rules
    unless rules.length ≤ 128 do throw "expanded transition exceeds 128 clauses"
    return {tail with rules}
  | n+1, env, defs, calls, ts => do
    Work.step
    let (rules,env,calls,rest) ← match invocation defs ts with
      | none => simpleP types arity env calls ts
      | some (dst,fn,ts) => do
        let i ← instantiateP types base env defs fn ts
        let b ← blockP types base arity n i.bindings i.earlier calls i.body
        let outer ← match dst,b.result with
          | none,_ => pure env
          | some x,some v => bindLocal types env x v
          | some _,none => throw ("no result from " ++ fn)
        pure (i.checked b,outer,b.calls,i.rest)
    let b ← blockP types base arity n env defs calls rest
    let all := rules ++ b.rules
    unless all.length ≤ 128 do throw "expanded transition exceeds 128 clauses"
    return {b with rules := all}

def instantiate (types : Catalog) (base env : Bindings) (defs : List Transition) (fn : String) (ts : Tokens) :=
  runParser (instantiateP types base env defs fn ts)

def simple (types : Catalog) (arity : Nat) (env : Bindings) (calls : Nat) (ts : Tokens) :=
  runParser (simpleP types arity env calls ts)

def block (types : Catalog) (base : Bindings) (arity n : Nat) (env : Bindings) (defs : List Transition)
    (calls : Nat) (ts : Tokens) := runParser (blockP types base arity n env defs calls ts)

end Hence.DSL.Source
