import FormalEVM.DSL.Service.Blocks

namespace FormalEVM.DSL.Service

/-- All files and imported interfaces are explicit theorem parameters. -/
structure Imports where
  source : List Nat
  base : Source.Imports
  interfaces : List (String × Interface)
  payable : List (String × String) := []

namespace Parser
open Source

private def endpoints (api : Source.Imports) (env : Bindings) :
    Nat → Catalog → Tokens → Except String (Catalog × Tokens)
  | 0,_,_ => .error "too many endpoints"
  | n+1,types,"endpoint" :: ty :: "using" :: name :: ts => do
    fresh types env ty
    let abi ← api.lookup name
    endpoints api env n {types with
      entities := (ty,[]) :: types.entities,
      endpoints := (ty,abi,.abi) :: types.endpoints} ts
  | _,types,ts => .ok (types,ts)

private def method (l : Language) (defs : List Transition) (ts : Tokens) :
    Except String (Entry × Tokens) := do
  let (payable,ts) := match ts with
    | "payable" :: more => (true,more)
    | _ => (false,ts)
  let name :: ts := ts | throw "expected method name"
  fresh l.types l.base name
  if name == "receive" then throw "use receive() without external for empty calldata"
  let (ps,more) ← arguments (parameter l.types) ts
  let env ← parameters l.types l.base ps false
  let b ← match more with
    | "{" :: ts => block l ps.length 64 env defs 0 ts
    | "=" :: fn :: more => do
      let i ← instantiate l.types l.base env defs fn more
      let b ← block l ps.length 64 i.bindings i.earlier 0 i.body
      let args := i.args.map (fun x => Action.rule ⟨[],.check x.expr⟩)
      pure {b.prepend args with rest := i.rest}
    | _ => throw "expected external body"
  return (⟨name,ps.map (·.kind.wire),b.results.map Kind.wire,payable,b.body⟩,b.rest)

private def members (l : Language) (c : Contract) :
    Nat → List Transition → Tokens → Except String (List Entry × Option Body)
  | 0,_,_ => .error "too many service declarations"
  | _,_,["}"] => .ok ([],none)
  | n+1,defs,"transition" :: name :: ts => do
    fresh l.types l.base name
    if defs.any (·.name == name) || name == "send" then throw "duplicate transition"
    let (ps,"{" :: more) ← arguments (parameter l.types) ts | throw "expected transition body"
    let env ← parameters l.types l.base ps true
    let b ← block l ps.length 64 env defs 0 more
    unless b.body.valid (b.results.map Kind.wire) {contract := c,inputs := ps.map (·.kind.wire)} do
      throw ("invalid transition " ++ name)
    let tr : Transition := ⟨name,ps,more.take (more.length - b.rest.length)⟩
    members l c n (tr :: defs) b.rest
  | n+1,defs,"external" :: ts => do
    let (e,rest) ← method l defs ts
    let (ms,r) ← members l c n defs rest
    return (e :: ms,r)
  | n+1,defs,"receive" :: "(" :: ")" :: "{" :: ts => do
    let b ← block l 0 64 l.base defs 0 ts
    unless b.results.isEmpty do throw "receive cannot return a value"
    let (ms,none) ← members l c n defs b.rest | throw "duplicate receive"
    return (ms,some b.body)
  | _,_,_ => .error "expected transition, external, receive or end of service"

/-- An extension can add events, ABI-only endpoints and methods. Its globals,
    invariants and lexical environment come from the imported base source. -/
def extend (i : Imports) (d : Declarations) (words : List String) (defs : List Transition) (ts : Tokens) :
    Except String Program := do
  let "extend" :: name :: "{" :: ts := ts | throw "expected extend Contract { ... }"
  unless name == d.spec.name && i.base.ambient && !d.spec.transient do throw "incompatible base"
  unless decide (i.interfaces.map Prod.fst).Nodup && decide i.payable.Nodup do
    throw "duplicate service imports"
  let (types,ts) ← endpoints {interfaces := i.interfaces} d.env 32 d.types ts
  for (ty,sig) in i.payable do
    let some (api,_) := types.endpoints.lookup ty | throw "unknown payable endpoint"
    unless api.functions.any (fun f => f.canonical == sig && f.mutability == .nonpayable) do
      throw "invalid payable method"
  let (events,ts) ← events 64 ts
  let c := {d.spec with events := d.spec.events ++ events}
  let (ms,r) ← members ⟨types,d.env,i.payable⟩ c 128 defs ts
  let p : Program := ⟨⟨d.spec,words⟩, events, ms, r⟩
  unless p.valid do throw "invalid extended contract or ABI"
  return p

end Parser

def parse (raw : List Nat) (i : Imports) : Except String Program := do
  unless raw.length ≤ 16384 do throw "extension exceeds 16384 bytes"
  let (d,words,defs) ← Source.elaborate i.source i.base
  Parser.extend i d words defs (← Source.tokenize raw)

structure Translation (raw : List Nat) (i : Imports) (p : Program) : Prop where
  decoded : (parse raw i).toOption = some p

theorem Translation.unique {raw : List Nat} {i : Imports} {a b : Program}
    (ha : Translation raw i a) (hb : Translation raw i b) : a = b :=
  Option.some.inj (ha.decoded.symm.trans hb.decoded)

end FormalEVM.DSL.Service
