import FormalEVM.DSL.Standard
import FormalEVM.DSL.Callback
import FormalEVM.DSL.Source.Methods

/- Parse a lender, an ABI-only callback, and a particular certified client.
   The two contracts are built independently of the Lean declarations checked
   against them. The deployment plan belongs to the same byte string. -/
namespace FormalEVM.DSL.FlashSource
open Source

structure Plan where
  creator : Nat
  nonce : Nat
  allowance : Nat
  pool : Nat
  borrower : Nat
  amounts : List Nat
  deriving Repr, DecidableEq

abbrev Window := Callback.Window

structure Project where
  plan : Plan
  lender : Contract
  client : Contract
  windows : List Window
  deriving Repr, DecidableEq

private def creator (s : String) : Except String Nat := do
  let '0' :: 'x' :: ds := s.toList | throw "expected 0x creator"
  unless ds.length == 40 do throw "creator must be a 20-byte address"
  ds.foldlM (init := 0) fun n c => do
    let b := c.toNat
    let d := if 48 ≤ b && b ≤ 57 then b - 48
             else if 97 ≤ b && b ≤ 102 then b - 87
             else if 65 ≤ b && b ≤ 70 then b - 55
             else 16
    unless d < 16 do throw "invalid hexadecimal creator"
    return 16*n + d

private def word (s : String) : Except String Nat := do
  let n ← literal s
  unless n < 2^256 do throw "expected uint256"
  return n

private def amounts : Nat → Tokens → Except String (List Nat × Tokens)
  | 0, _ => .error "more than 128 loan requests"
  | n+1, x :: sep :: ts => do
    let v ← word x
    if sep == "]" then return ([v],ts)
    unless sep == "," do throw "expected , or ]"
    let (xs,rest) ← amounts n ts
    return (v :: xs,rest)
  | _,_ => .error "unterminated loan requests"

private def deploymentPlan (ts : Tokens) : Except String (Plan × Tokens) := do
  let "deploy" :: "Flash" :: "{" :: "creator" :: "=" :: sender :: "nonce" :: "=" :: nonce ::
      "allowance" :: "=" :: n :: "pool" :: "=" :: x :: "borrower" :: "=" :: y ::
      "amounts" :: "=" :: "[" :: ts := ts | throw "expected a complete deploy Flash block"
  let (xs, "}" :: rest) ← (match ts with
    | "]" :: more => pure ([],more)
    | _ => amounts 128 ts) | throw "expected } after loan requests"
  let p : Plan := ⟨← creator sender,← word nonce,← word n,← word x,← word y,xs⟩
  unless p.nonce < 2^64-2 do throw "expected three consecutive CREATE nonces"
  unless p.pool + p.borrower ≤ 10^24 do throw "funding exceeds the token supply"
  return (p,rest)

private abbrev Targets := List (String × Interface × Dependency)

/-- Only an explicitly declared Borrower parameter can open the window.
    It is never granted to the asset or to an address-valued local. -/
private def interaction (targets : Targets) (env : Bindings) (target method : String)
    (ty : Ty) (ts : Tokens) : Except String (Interaction × Tokens) := do
  let some (api,dep) := targets.lookup target | throw ("not an endpoint " ++ target)
  let some sig := api.select? method ty | throw ("unknown method or result " ++ method)
  let (args,rest) ← arguments (value {} env) ts
  unless sig.inputs == args.map (·.kind.wire) do throw ("invalid arguments to " ++ method)
  let i : Interaction := ⟨(← resolve env target).expr,sig,args.map (·.expr),dep,.closed⟩
  if dep != .abi then return (i,rest)
  let "during" :: phase :: rest := rest | throw "borrower calls require during <phase>"
  fresh {} [] phase
  -- Deferred until all declarations have been read. Unknown phases are errors.
  return ({i with policy := .callback [] phase},rest)

private def body (targets : Targets) (arity : Nat) :
    Nat → Bindings → Nat → Tokens → Except String Block
  | 0, _, _, _ => .error "method exceeds 64 statements"
  | _+1, env, calls, "return" :: ts => do
    let (v,"}" :: rest) ← value {} env ts | throw "expected } after return"
    return ⟨[],some v,calls,rest⟩
  | n+1, env, calls, ts => do
    let (rs,env,calls,rest) ← match ts with
      | "let" :: x :: ":" :: "Nat" :: "=" :: "call" :: t :: "." :: fn :: more => do
        fresh {} env x
        let (i,rest) ← interaction targets env t fn .uint more
        let inner : Bindings := (x,⟨.nat,.response calls,false⟩) :: env
        pure ([Rule.mk [] (.call i)],inner,calls+1,rest)
      | "require" :: "call" :: t :: "." :: fn :: more => do
        let (i,rest) ← interaction targets env t fn .bool more
        pure ([⟨[],.call i⟩,⟨[],.require (.response calls) none⟩],env,calls+1,rest)
      | "require" :: more => do
        let (test,rest) ← condition {} env more
        let (reason,rest) ← match rest with
          | "else" :: name :: args => do
            let (vs,rest) ← arguments (value {} env) args
            pure (some (Notice.mk name (vs.map (·.kind.wire)) (vs.map (·.expr))),rest)
          | _ => pure (none,rest)
        pure ([⟨[],.require test reason⟩],env,calls,rest)
      | _ => simple {} arity env calls ts
    let b ← body targets arity n env calls rest
    return {b with rules := rs ++ b.rules}

private def param : Tokens → Except String (Param × Tokens)
  | x :: ":" :: "Borrower" :: ts => .ok (⟨x,.address,false⟩,ts)
  | x :: ":" :: "Nat" :: ts => .ok (⟨x,.nat,false⟩,ts)
  | _ => .error "expected a Borrower or Nat"

private def methods (base : Bindings) (targets : Targets) (hook : Option Interface) :
    Nat → Tokens → Except String (List Method × List Window × Tokens)
  | 0, _ => .error "too many external methods"
  | _, "}" :: rest => .ok ([],[],rest)
  | n+1, ts => do
    let (view,name,decl,ts) ← match ts with
      | "external" :: "view" :: name :: more => pure (true,name,[],more)
      | "external" :: name :: more => pure (false,name,[],more)
      | "callback" :: phase :: "." :: name :: more => do
        unless hook.isSome do throw "client cannot open a callback phase"
        fresh {} base phase
        pure (false,name,[Callback.Window.mk name phase],more)
      | _ => throw "expected external method or callback phase.method"
    fresh {} base name
    let (ps,ts) ← arguments param ts
    let env ← parameters {} base ps false
    let mut endpoints := targets
    for p in ps do
      if p.kind == .address then
        let some abi := hook | throw "Borrower endpoint is undeclared"
        endpoints := (p.name,abi,.abi) :: endpoints
    let b ← match view,ts with
      | true,"=" :: more => do
        let (v,rest) ← value {} env more
        pure (Block.mk [] (some v) 0 rest)
      | false,"{" :: more => body endpoints ps.length 64 env 0 more
      | _,_ => throw "expected external method body"
    let some result := b.result | throw "missing result"
    let sig : Signature := ⟨name,ps.map (·.kind.wire),result.kind.wire,
      if view then .view else .nonpayable⟩
    let (ms,windows,rest) ← methods base targets hook n b.rest
    return (⟨sig,b.rules,result.expr⟩ :: ms,decl ++ windows,rest)


private def resolveSites (windows : List Window) (m : Method) : Except String Method := do
  let rules ← m.body.mapM fun r => do
    let .call i := r.clause | return r
    let .callback _ phase := i.policy | return r
    let [w] := windows.filter (·.phase == phase)
      | throw ("expected one callback declaration for phase " ++ phase)
    return {r with clause := .call {i with policy := .callback [w.allowed] phase}}
  return {m with body := rules}

def parse (raw links : List Nat) : Except String Project := do
  unless raw.length ≤ 4096 do throw "Flash project exceeds 4096 bytes"
  let [pool,asset,_] := links | throw "expected lender, token and client links"
  let (plan,ts) ← deploymentPlan (← tokenize raw)
  let sites := plan.creator :: links
  unless sites.all (fun n => 10 < n && n < 2^160) && decide sites.Nodup do
    throw "expected distinct addresses outside Cancun precompiles"
  let "interface" :: "BorrowerABI" :: "{" :: hook :: "(" :: "uint256" :: "," ::
      "uint256" :: ")" :: ":" :: "bool" :: "}" :: ts := ts
    | throw "expected BorrowerABI"
  let callback : Interface := {functions := [⟨hook,[.uint,.uint],.bool,.nonpayable⟩]}
  let "contract" :: "Flash" :: "{" ::
      "endpoint" :: "Asset" :: "using" :: "TokenABI" :: "certified" :: "Token" ::
      "endpoint" :: "Borrower" :: "using" :: "BorrowerABI" ::
      "links" :: "distinct" :: "{" :: "lender" :: ":" :: "address" ::
      "asset" :: ":" :: "Asset" :: "}" :: ts := ts
    | throw "expected Flash, its token and borrower dependencies and links"
  let addr : Bindings := [("lender",⟨.address,.addr pool,false⟩)]
  let (xs,as,env,ts) ← state {} 16 (("asset",⟨.entity "Asset",.addr asset,false⟩) :: addr) ts
  let (es,"error" :: err :: "(" :: "Nat" :: "," :: "Nat" :: ")" :: ts) ← events 16 ts
    | throw "expected settlement error with two amounts"
  let targets : Targets := [("asset",Standard.TokenABI,.certified "Token")]
  let (ms,windows,ts) ← methods env targets (some callback) 16 ts
  let ms ← ms.mapM (resolveSites windows)
  let lender : Contract :=
    { name := "Flash", scalars := xs, addresses := as, methods := ms,
      events := es, errors := [⟨err,[.uint,.uint]⟩] }
  unless !windows.isEmpty && Callback.valid windows lender do
    throw "expected one opening per callback and a closed payment using no lender state"
  let "contract" :: "FlashClient" :: "{" :: "links" :: "{" :: "lender" :: ":" ::
      "certified" :: "Flash" :: "}" :: ts := ts | throw "expected FlashClient linked to Flash"
  let (cs,[],[]) ← methods addr [("lender",lender.abi,.certified "Flash")] none 16 ts
    | throw "expected end of FlashClient"
  let client : Contract := { name := "FlashClient", methods := cs }
  unless client.valid && client.abi == callback do throw "client must implement BorrowerABI"
  return ⟨plan,lender,client,windows⟩

structure Translation (raw links : List Nat) (plan : Plan) (lender client : Contract) : Prop where
  decoded : (parse raw links).toOption = some ⟨plan,lender,client,[⟨"repay","flash"⟩]⟩

end FormalEVM.DSL.FlashSource
