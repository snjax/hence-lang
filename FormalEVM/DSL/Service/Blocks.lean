import FormalEVM.DSL.Service.Core

namespace FormalEVM.DSL.Service.Parser
open Source

structure Language where
  types : Catalog
  base : Bindings
  /-- Pairs of endpoint type and payable canonical ABI signature. -/
  payable : List (String × String) := []

structure Statements where
  body : Body
  results : List Kind
  rest : Tokens

def Statements.prepend (s : Statements) (xs : List Action) : Statements :=
  {s with body := match s.body with
    | .finish acts ys => .finish (xs ++ acts) ys
    | .branch acts test a b => .branch (xs ++ acts) test a b}

private def localBinding (l : Language) (env : Bindings) (name : String) (v : Value) :
    Except String Bindings := do
  fresh l.types env name
  return (name,{v with writable := false}) :: env

private def asEndpoint (l : Language) (env : Bindings) (name ty : String)
    (ts : Tokens) : Except String (Bindings × Tokens) := do
  -- An arbitrary address can acquire only an ABI. A runtime cast cannot
  -- manufacture evidence of an assumption or of a code certificate.
  let some (_, .abi) := l.types.endpoints.lookup ty | throw "expected an ABI-only endpoint"
  unless (l.types.entities.lookup ty) == some [] do throw "expected an endpoint without fields"
  let (addr,rest) ← atom l.types env ts
  unless addr.kind == .address do throw "endpoint requires an address"
  return (← localBinding l env name ⟨.entity ty,addr.expr,false⟩,rest)

private def transfer (l : Language) (env : Bindings) (guards : List Expr)
    (ts : Tokens) : Except String (Action × Tokens) := do
  let ([target,amount],rest) ← arguments (value l.types env) ts | throw "expected send(address, amount)"
  unless target.kind.wire == .address do throw "send requires an address"
  return (.send target.expr (← amount.nat) guards,rest)

private def paid (l : Language) (env : Bindings) (ts : Tokens) (rules : List Rule) (payment : Tokens) :
    Except String (List Action × Tokens) := do
  let "let" :: _ :: ":" :: _ :: "=" :: "call" :: target :: _ := ts |
    throw "value must follow a typed call"
  let [r] := rules | throw "expected one call"
  let .call i := r.clause | throw "expected an external method"
  let .entity ty := (← resolve env target).kind | throw "expected an endpoint"
  unless l.payable.contains (ty,i.method.canonical) do throw "method is not payable"
  let (v,rest) ← value l.types env payment
  return ([.rule r (some (← v.nat))],rest)

private def step (l : Language) (arity : Nat) (env : Bindings) (calls : Nat) (ts : Tokens) :
    Except String (List Action × Bindings × Nat × Tokens) := do
  match ts with
  | "send" :: more =>
    let (a,rest) ← transfer l env [] more
    return ([a],env,calls,rest)
  | "let" :: x :: ":" :: ty :: "=" :: more =>
    unless more.head? == some "call" do
      let (env,rest) ← asEndpoint l env x ty more
      return ([],env,calls,rest)
  | _ => pure ()
  let (rs,next,n,rest) ← simple l.types arity env calls ts
  if let "value" :: more := rest then
    let (xs,rest) ← paid l env ts rs more
    return (xs,next,n,rest)
  return (rs.map (fun r => .rule r),next,n,rest)

private def invoked (defs : List Transition) (ts : Tokens) : Option (Option String × String × Tokens) := do
  let (dst,fn,args) ← match ts with
    | "let" :: x :: "=" :: f :: "(" :: more => some (some x,f,"(" :: more)
    | f :: "(" :: more => some (none,f,"(" :: more)
    | _ => none
  guard (defs.any (·.name == fn))
  return (dst,fn,args)

private def checks (values : List Value) : List Action :=
  values.map fun x => .rule ⟨[],.check x.expr⟩

private def result (l : Language) (env : Bindings) (ts : Tokens) : Except String Statements := do
  let (vs,"}" :: rest) ← (match ts with
    | "(" :: _ => arguments (value l.types env) ts
    | _ => do
      let (v,rest) ← value l.types env ts
      return ([v],rest)) | throw "expected } after return"
  if vs.isEmpty || vs.any (fun v => v.kind == .bytes32 || v.kind == .text) then
    throw "expected static ABI results"
  return ⟨.finish [] (vs.map (·.expr)),vs.map (·.kind),rest⟩

private def countCalls (xs : List Action) : Nat :=
  xs.countP fun
    | .rule ⟨_,.call _⟩ _ => true
    | _ => false

/-- Inline a lexical transition with checks for partial arithmetic. Branches
    terminate independently; neither an unchosen branch nor a native payment
    allocates an ABI response slot. -/
def block (l : Language) (arity : Nat) : Nat → Bindings → List Transition → Nat → Tokens →
    Except String Statements
  | 0,_,_,_,_ => .error "too many statements or nested transitions"
  | _+1,_,_,_,"}" :: rest => .ok ⟨.finish [] [],[],rest⟩
  | n+1,env,defs,calls,"if" :: ts => do
    let (p,"{" :: more) ← condition l.types env ts | throw "expected if condition { ... }"
    if let "send" :: args := more then
      let (a,"}" :: rest) ← transfer l env [p] args | throw "expected } after conditional send"
      return (← block l arity n env defs calls rest).prepend [a]
    let yes ← block l arity n env defs calls more
    let "else" :: "{" :: more := yes.rest | throw "expected else { ... }"
    let no ← block l arity n env defs calls more
    let "}" :: rest := no.rest | throw "conditional branches must end the method"
    unless yes.results == no.results do throw "inconsistent return types"
    return ⟨.branch [] p yes.body no.body, yes.results, rest⟩
  | n+1,env,defs,calls,"return" :: ts => do
    let some (_,fn,args) := invoked defs ts | result l env ts
    let i ← instantiate l.types l.base env defs fn args
    let "}" :: rest := i.rest | throw "expected } after returned transition"
    let b ← block l arity n i.bindings i.earlier calls i.body
    return {b.prepend (checks i.args) with rest}
  | n+1,env,defs,calls,ts => do
    let (xs,env,calls,rest) ← match invoked defs ts with
      | none => step l arity env calls ts
      | some (dst,fn,args) => do
        let i ← instantiate l.types l.base env defs fn args
        let b ← block l arity n i.bindings i.earlier calls i.body
        let .finish xs ys := b.body | throw "a branching transition must be returned directly"
        let vs := (b.results.zip ys).map (fun (k,e) => Value.mk k e false)
        let env ← match dst,vs with
          | none,_ => pure env
          | some x,[v] => localBinding l env x v
          | _,_ => throw "expected a single returned value"
        pure (checks i.args ++ xs ++ checks vs, env, calls + countCalls xs, i.rest)
    let b ← block l arity n env defs calls rest
    return b.prepend xs

end FormalEVM.DSL.Service.Parser
