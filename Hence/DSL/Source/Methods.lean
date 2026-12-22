import Hence.DSL.Source.Blocks

namespace Hence.DSL.Source

private def component : Tokens → Except String ((Ty × Bool) × Tokens)
  | "indexed" :: "address" :: ts => .ok ((.address,true),ts)
  | "address" :: ts => .ok ((.address,false),ts)
  | "indexed" :: "UInt" :: ts => .ok ((.uint,true),ts)
  | "UInt" :: ts => .ok ((.uint,false),ts)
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

def invariantP (types : Catalog) (env : Bindings) : Tokens → Parsing (Invariant × Tokens)
  | "each" :: name :: ":" :: entityName :: "," :: more => do
    fresh types env name
    unless (types.entities.lookup entityName).isSome do
      throw ("unknown entity " ++ entityName)
    -- Invariant.every supplies the bound address in argument 0.
    let scope := (name,Value.mk (.entity entityName) (.arg 0) false) :: env
    let (p,rest) ← conditionP types scope more
    return (.every p,rest)
  | "sum" :: "(" :: owner :: "." :: field :: ")" :: "=" :: ts => do
    unless ((types.entities.lookup owner).getD []).contains field do
      throw ("unknown field " ++ owner ++ "." ++ field)
    let (rhs,rest) ← valueP types env ts
    return (.sum field (← rhs.nat),rest)
  | ts => do
    if let name :: "(" :: _ := ts then
      if (types.curves.lookup name).isSome then return ← Curve.invariantP types env ts
    let (p,rest) ← conditionP types env ts
    return (.holds p,rest)

def invariant (types : Catalog) (env : Bindings) (ts : Tokens) :=
  runParser (invariantP types env ts)

def invariants (types : Catalog) (env : Bindings) : Nat → Tokens → Except String (List Invariant × Tokens)
  | 0, _ => .error "too many invariants"
  | n+1, "invariant" :: ts => do
    let (inv,more) ← invariant types env ts
    let (is,rest) ← invariants types env n more
    return (inv :: is,rest)
  | _, ts => .ok ([],ts)

private def names (types : Catalog) : Nat → Bindings → Tokens →
    Except String (List String × Kind × Bool × Tokens)
  | 0, _, _ => .error "too many state variables"
  | n+1, env, name :: sep :: more => do
    fresh types env name
    match sep,more with
    | ",",_ =>
      let (xs,k,checked,rest) ← names types n ((name,⟨.nat,.scalar name,true⟩) :: env) more
      return (name :: xs,k,checked,rest)
    | ":", "UInt" :: rest => return ([name],.nat,false,rest)
    | ":", "uint256" :: rest =>
      if (types.entities.lookup "uint256").isSome then throw "ambiguous uint256 state type"
      return ([name],.nat,true,rest)
    | ":", "address" :: rest => return ([name],.address,false,rest)
    | ":", "bytes32" :: rest => return ([name],.bytes32,false,rest)
    | ":", t :: rest =>
      unless (types.endpoints.lookup t).isSome do throw ("unknown state type " ++ t)
      return ([name],.entity t,false,rest)
    | _,_ => throw "expected state type"
  | _,_,_ => .error "expected a state declaration"

def stateFields (types : Catalog) : Nat → Bindings → Tokens →
    Except String (List String × List String × List String × Bindings × Tokens)
  | 0, _, _ => .error "too many state declarations"
  | n+1, env, "state" :: ts => do
    let (vars,k,checked,ts) ← names types (ts.length+1) env ts
    let new : Bindings := vars.map fun name => (name,⟨k,.scalar name,true⟩)
    let (xs,addrs,words,env,rest) ← stateFields types n (new ++ env) ts
    if k.wire == .address then return (xs,vars ++ addrs,words,env,rest)
    return (vars ++ xs,addrs,if checked then vars ++ words else words,env,rest)
  | _, env, ts => .ok ([],[],[],env,ts)

/-- Other profiles must opt in to the checked write pass before accepting
a declaration. Dropping the list here would silently remove its checks. -/
def state (types : Catalog) (n : Nat) (env : Bindings) (ts : Tokens) :
    Except String (List String × List String × Bindings × Tokens) := do
  let (xs,addrs,[],env,rest) ← stateFields types n env ts
    | throw "uint256 state requires the scalar contract profile"
  return (xs,addrs,env,rest)

private def body (types : Catalog) (arity : Nat) (base env : Bindings) (defs : List Transition) (view : Bool)
    (ts : Tokens) : Parsing Block := do
  match view,ts with
  | true, "=" :: more =>
    let (v,rest) ← valueP types env more
    return ⟨[],some v,0,rest⟩
  | _, "{" :: more => blockP types base arity 64 env defs 0 more
  | false, "=" :: fn :: more =>
    let i ← instantiateP types base env defs fn more
    let b ← blockP types base arity 64 i.bindings i.earlier 0 i.body
    -- Old aliases only passed total ABI atoms. Preserve their exact AST.
    -- Evaluate arithmetic arguments even when the transition ignores one.
    let checks := i.args.filterMap fun v => match v.expr with
      | .add .. | .sub .. | .mul .. | .div .. => some (Rule.mk [] (.check v.expr))
      | _ => none
    return {b with rules := checks ++ b.rules, rest := i.rest}
  | _,_ => throw "expected an external method body"

/-- Wire annotations are allowed only on external inputs. A pair is
    one ABI tuple and one mathematical UInt, occupying two calldata words. -/
private def externalParam (types : Catalog) (ts : Tokens) :
    Except String ((Param × Bool) × Tokens) := do
  let (p,rest) ← parameter types ts
  match rest with
  | "@" :: wire =>
    unless p.kind == .nat && !p.storage do throw "expected UInt before @"
    match wire with
    | "uint256" :: more => return ((p,false),more)
    | "{" :: "uint256" :: "," :: "uint256" :: "}" :: more => return ((p,true),more)
    | _ => throw "expected uint256 or {uint256,uint256} after @"
  | _ => return ((p,false),rest)

private def externalArgs (types : Catalog) (base : Bindings) (ps : List (Param × Bool)) :
    Except String (Bindings × List Ty) := do
  let _ ← parameters types base (ps.map Prod.fst) false
  let mut env := base
  let mut inputs := []
  let mut offset := 0
  for (p,pair) in ps do
    let value := if pair then Expr.add (.mul (.arg offset) (.lit (2^256))) (.arg (offset+1))
                 else .arg offset
    env := (p.name,⟨p.kind,value,false⟩) :: env
    inputs := if pair then Ty.uintLo :: Ty.uintHi :: inputs else p.kind.wire :: inputs
    offset := offset + if pair then 2 else 1
  return (env,inputs.reverse)

/-- A short external signature forwards the exact named suffix of a
    transition. Its prefix is bound in contract scope, outside the ABI. -/
private def forward (types : Catalog) (base : Bindings) (defs : List Transition)
    (ts : Tokens) : Parsing (List Ty × Block) := do
  let word : Tokens → Except String (String × Tokens)
    | x :: more => .ok (x,more)
    | [] => .error "expected a forwarded parameter"
  let (names,"=" :: fn :: more) ← arguments word ts | throw "expected a transition alias"
  let some tr := defs.find? (·.name == fn) | throw ("unknown transition " ++ fn)
  let ps := tr.params.drop (tr.params.length - names.length)
  unless ps.map (·.name) == names do throw "expected the trailing transition parameters in order"
  let (env,inputs) ← externalArgs types base (ps.map (·,false))
  let i ← instantiateP types base base defs fn more (← names.mapM (fun n => do return ← resolve env n))
  let b ← blockP types base inputs.length 63 i.bindings i.earlier 0 i.body
  return (inputs,{b with rules := i.checked b,rest := i.rest})

def externalMethodP (types : Catalog) (transient : Bool) (base : Bindings)
    (defs : List Transition) (ts : Tokens) (separateViews := false) :
    Parsing ((Method × Bool) × Tokens) := do
  let (mutability,ts) := match ts with
    | "view" :: more => (Mutability.view,more)
    | "pure" :: more => (Mutability.pure,more)
    | _ => (Mutability.nonpayable,ts)
  let name :: ts := ts | throw "expected an external method name"
  -- Imported models may expose a getter with its field's name. Parameters
  -- and the body still resolve against the full set of state bindings.
  fresh types (if separateViews && mutability == .view then [] else base) name
  let short := match ts with
    | "(" :: _ :: "," :: _ | "(" :: _ :: ")" :: _ => true
    | _ => false
  let (inputs,domain,b) ← if short && mutability == .nonpayable then do
      let (inputs,b) ← forward types base defs ts
      pure (inputs,[],b)
    else do
      let (ps,more) ← arguments (externalParam types) ts
      let (env,inputs) ← externalArgs types base ps
      let (domain,more) ← match more with
        | "where" :: ts => do
          let (tests,rest) ← requireChain types env 128 ts
          pure (tests.map (fun p => Rule.mk [] (.require p none)),rest)
        | _ => pure ([],more)
      let b ← body types inputs.length base env defs (mutability != .nonpayable) more
      pure (inputs,domain,b)
  let (ty,result) := match b.result with
    | some v => (v.kind.wire,v.expr)
    | none => (Ty.unit,Expr.lit 0)
  let sig : Signature := ⟨name,inputs,ty,mutability⟩
  let rules := if transient then guardCalls b.rules else b.rules
  unless domain.length + rules.length ≤ 128 do throw "method exceeds 128 clauses"
  return ((⟨sig,domain ++ rules,result⟩,b.result.any (·.kind == .bytes32)),b.rest)

def methodTableP (types : Catalog) (transient : Bool) (base : Bindings) : Nat → List Transition → Tokens →
    Parsing (List (Method × Bool) × List Transition)
  | 0, _, _ => throw "too many methods"
  | _, defs, ["}"] => pure ([],defs)
  | n+1, defs, "transition" :: name :: ts => do
    fresh types base name
    if defs.any (·.name == name) then throw "duplicate transition"
    let (ps,"{" :: more) ← arguments (parameter types) ts | throw "expected transition body"
    let env ← parameters types base ps true
    let b ← blockP types base ps.length 64 env defs 0 more
    let tr : Transition := ⟨name,ps,more.take (more.length - b.rest.length)⟩
    methodTableP types transient base n (tr :: defs) b.rest
  | n+1, defs, "external" :: ts => do
    let (m,rest) ← externalMethodP types transient base defs ts
    let (ms,defs) ← methodTableP types transient base n defs rest
    return (m :: ms,defs)
  | _, _, _ => throw "expected a transition, external method or end of contract"

def methodTable (types : Catalog) (transient : Bool) (base : Bindings) (fuel : Nat)
    (defs : List Transition) (ts : Tokens) :=
  runParser (methodTableP types transient base fuel defs ts)

def methods (types : Catalog) (transient : Bool) (base : Bindings) (fuel : Nat)
    (defs : List Transition) (ts : Tokens) : Except String (List (Method × Bool)) :=
  Prod.fst <$> methodTable types transient base fuel defs ts

/-- Profiles without nominal bytes32 outputs must not silently erase them. -/
def plainMethodsP (types : Catalog) (transient : Bool) (base : Bindings) (fuel : Nat) (ts : Tokens) :
    Parsing (List Method) := do
  let (ms,_) ← methodTableP types transient base fuel [] ts
  if ms.any Prod.snd then throw "bytes32 result unsupported by this profile"
  return ms.map Prod.fst

def plainMethods (types : Catalog) (transient : Bool) (base : Bindings) (fuel : Nat) (ts : Tokens) :=
  runParser (plainMethodsP types transient base fuel ts)

end Hence.DSL.Source
