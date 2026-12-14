import FormalEVM.DSL.TokenSource.Expressions

/- External token inputs are inert ASCII bytes. Parse declarations, validate
   bindings and expand calls with lexical scope. The supported backend is a
   separate constraint, checked only after the actual clauses have been built. -/
namespace FormalEVM.DSL.TokenSource

private structure Transition where
  name : String
  params : Bindings
  constants : Bindings
  body : Tokens

private def simple (env : Bindings) : Tokens → Except String (Clause × Tokens)
  | "require" :: rest => do
    let (test, "else" :: ts) ← condition env rest | throw "expected a typed error after require"
    let (failure, ts) ← invocation env ts
    return (.require test (some failure), ts)
  | "emit" :: ts => do
    let (event, ts) ← invocation env ts
    return (.emit event,ts)
  | ts => do
    -- A let binding holds a value. It cannot be written through as an alias.
    unless (match ts with
      | _ :: "." :: "balance" :: _ | "limit" :: "(" :: _ => true
      | _ => false) do throw "expected an entity field or relation"
    let (target, op :: ts) ← value env ts | throw "expected a write"
    if let "?" :: rest := ts then
      unless op == "=" do throw "expected = ?"
      return (.write target.2 .unknown, rest)
    let (v, rest) ← value env ts
    let n ← expect v .uint
    let diff ← match op with
      | "=" => pure (Change.assign n)
      | "+=" => pure (Change.credit n)
      | "-=" => pure (Change.debit n)
      | _ => throw "expected =, += or -="
    return (.write target.2 diff, rest)

private structure Block where
  rules : List Rule
  result : Option Value
  rest : Tokens

private def block : Nat → Bindings → Option Transition → List Expr → Tokens → Except String Block
  | 0, _, _, _, _ => .error "block exceeds statement limit"
  | _+1, _, _, _, "}" :: rest => .ok ⟨[],none,rest⟩
  | _+1, env, _, _, "return" :: ts => do
    let (v, "}" :: rest) ← value env ts | throw "expected return value as last statement"
    return ⟨[],some v,rest⟩
  | fuel+1, env, tr, guards, "let" :: x :: "=" :: ts => do
    fresh env x
    let (v, rest) ← value env ts
    let b ← block fuel ((x,v) :: env) tr guards rest
    return {b with rules := ⟨guards,.check v.2⟩ :: b.rules}
  | fuel+1, env, tr, guards, "if" :: ts => do
    let (test, "{" :: ts) ← condition env ts | throw "expected if condition { ... }"
    let inner ← block fuel env tr (guards ++ [test]) ts
    unless inner.result.isNone do throw "nested return"
    let b ← block fuel env tr guards inner.rest
    return {b with rules := inner.rules ++ b.rules}
  | fuel+1, env, tr, guards, ts => do
    if let some t := tr then
      if ts.head? == some t.name then
        let (args, ts) ← invocation env ts
        unless t.params.map (·.2.1) == args.inputs do throw "wrong transition arguments"
        let values := t.params.zipWith (fun p e => (p.1,p.2.1,e)) args.args
        let inner ← block fuel (values ++ t.constants) none guards t.body
        let checks := args.args.map fun e => Rule.mk guards (.check e)
        let b ← block fuel env tr guards ts
        return {b with rules := checks ++ inner.rules ++ b.rules}
    let (c, rest) ← simple env ts
    let b ← block fuel env tr guards rest
    return {b with rules := ⟨guards,c⟩ :: b.rules}

private def members (env : Bindings) :
    Nat → Option Transition → Tokens → Except String (List Method)
  | 0, _, _ => .error "too many declarations"
  | _+1, _, ["}"] => .ok []
  | fuel+1, none, "transition" :: name :: ts => do
    fresh env name
    let (args, "{" :: body) ← parameters env ts | throw "expected transition parameters and body"
    let b ← block 64 (args ++ env) none [] body
    unless b.result.isNone do throw "transfer transition must have no result"
    let t : Transition := ⟨name,args,env,body.take (body.length - b.rest.length)⟩
    members env fuel (some t) b.rest
  | fuel+1, tr, "external" :: "view" :: name :: ts => do
    let (args, "=" :: ts) ← parameters env ts | throw "expected view parameters and expression"
    let (v, rest) ← value (args ++ env) ts
    let m : Method := ⟨⟨name,args.map (·.2.1),v.1,.view⟩,[],v.2⟩
    return m :: (← members env fuel tr rest)
  | fuel+1, tr, "external" :: name :: ts => do
    let (args, "{" :: ts) ← parameters env ts | throw "expected external parameters and body"
    let b ← block 64 (args ++ env) tr [] ts
    let some v := b.result | throw "missing result"
    let m : Method := ⟨⟨name,args.map (·.2.1),v.1,.nonpayable⟩,b.rules,v.2⟩
    return m :: (← members env fuel tr b.rest)
  | _, _, _ => .error "expected token method, one transition or final }"

/-- Public entry for the non-abbreviated syntax. This computes the mathematical
    contract even when its behaviour is not covered by the fixed-supply backend. -/
def declarations (name : String) (ts : Tokens) : Except String Contract := do
  let "entity" :: "Account" :: "(" :: "owner" :: ":" :: "address" :: ")" ::
      "{" :: "balance" :: ":" :: "Nat" :: "}" ::
      "relation" :: "limit" :: "(" :: "Account" :: "," :: "Account" :: ")" :: ":" :: "Nat" ::
      "const" :: supply :: "=" :: ts := ts | throw "expected Account, limit and supply declarations"
  fresh [] supply
  let (n, "const" :: unlimited :: "=" :: ts) ← amount ts | throw "expected unlimited constant"
  let constants : Bindings := [(supply,.uint,.lit n)]
  fresh constants unlimited
  let (m, "-" :: "1" :: "invariant" :: "sum" :: "(" :: "Account" :: "." :: "balance" :: ")" ::
      "=" :: ts) ← amount ts | throw "expected upper bound and sum(Account.balance) invariant"
  unless m > 0 do throw "invalid upper bound"
  let env := (unlimited,Ty.uint,Expr.lit (m-1)) :: constants
  let (total, "constructor" :: "(" :: ")" :: "{" :: ts) ← value env ts
    | throw "expected declared total and constructor"
  let creation ← block 64 env none [] ts
  unless creation.result.isNone do throw "constructor cannot return"
  let methods ← members env 16 none creation.rest
  let c : Contract := {
    name, fields := ["balance"], relations := ["limit"],
    invariants := [.sum "balance" (← expect total .uint)], creation := creation.rules, methods,
    events := Standard.TokenABI.events, errors := Standard.TokenABI.errors}
  unless c.implementsABI Standard.TokenABI do throw "invalid body or incompatible TokenABI"
  return c

def parse (raw : List Nat) : Except String Contract := do
  let (contract, ts) ← header raw
  match ts with
  | "implements" :: "TokenABI" :: "{" :: rest => declarations contract rest
  | "is" :: "FixedToken" :: "{" :: "name" :: "=" :: "\"" :: label ::
      "symbol" :: "=" :: "\"" :: ticker :: "decimals" :: "=" :: d ::
      "supply" :: "=" :: rest =>
    let (supply, ["}"]) ← amount rest | throw "expected supply and final }"
    return model ⟨contract,label,ticker,← natural d,supply⟩
  | _ => throw "expected implements TokenABI or is FixedToken"

/-- Backend selection is intentionally separate from parsing. The ordinary
    declaration and the shorthand must agree after names and lets are resolved. -/
def profile (c : Contract) : Except String Parameters := do
  let [Invariant.sum _ (.lit supply)] := c.invariants | throw "expected fixed total"
  let some (Expr.text label) := (c.method "name").map (·.result) | throw "expected name literal"
  let some (Expr.text ticker) := (c.method "symbol").map (·.result) | throw "expected symbol literal"
  let some (Expr.byte places) := (c.method "decimals").map (·.result) | throw "expected uint8 decimals"
  let p : Parameters := ⟨c.name,label,ticker,places,supply⟩
  unless 0 < supply && supply < 2^80 && places < 256 do throw "expected positive uint80 supply and uint8 decimals"
  unless !label.isEmpty && label.length ≤ 12 && !ticker.isEmpty && ticker.length ≤ 3 &&
      label.toList.all (fun t => t.isAlphanum || [' ','.','_','-'].contains t) &&
      ticker.toList.all Char.isAlphanum do throw "unsupported metadata"
  let template := model p
  unless c.creation == template.creation do throw "constructor differs from the certified token"
  for m in template.methods do
    unless c.method m.name == some m do throw ("unsupported implementation of " ++ m.name)
  unless c == template do throw "unexpected token declarations or method order"
  return p

structure Translation (raw : List Nat) (c : Contract) : Prop where
  decoded : (parse raw).toOption = some c

/-- Total projection for a consumer's request. A translation witness rules out
    the fallback branch and pins every byte of the requested contract. -/
def decode (raw : List Nat) : Contract :=
  (parse raw).toOption.getD {name := "", methods := []}

theorem Translation.bind {raw : List Nat} {c : Contract} (h : Translation raw c)
    (P : Contract → Prop) (proof : P c) : Translation raw (decode raw) ∧ P (decode raw) := by
  have eq : decode raw = c := by simp [decode, h.decoded]
  rw [eq]
  exact ⟨h,proof⟩

end FormalEVM.DSL.TokenSource
