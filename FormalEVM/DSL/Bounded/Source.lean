import FormalEVM.DSL.Bounded
import FormalEVM.DSL.Source

/- The lexical phase and ordinary methods use exactly the contract grammar.
   Extension points are the bounded fields at the start of the declaration,
   a parameterized initializer, then whole-string readers and writers before
   the ordinary methods. A dynamic argument cannot leak into a scalar term. -/
namespace FormalEVM.DSL.Bounded
open Source

private def stringLimit (digits : String) : Except String Nat := do
  let width ← literal digits
  unless 0 < width && width ≤ 64 do throw "expected String[1] through String[64]"
  return width

private def strings : Nat → Bindings → Tokens → Except String (List Field × Bindings × Tokens)
  | 0,_,_ => .error "too many bounded fields"
  | n+1,env,"state" :: name :: ":" :: "String" :: "[" :: size :: "]" :: more => do
    fresh {} env name
    let f := Field.mk name (← stringLimit size)
    let (fields,env,rest) ← strings n ((name,⟨.text,.text "",false⟩) :: env) more
    return (f :: fields,env,rest)
  | _+1,env,ts => .ok ([],env,ts)

private def param : Tokens → Except String ((String × Input) × Tokens)
  | x :: ":" :: "String" :: "[" :: size :: "]" :: ts => do
    return ((x,.text (← stringLimit size)),ts)
  | x :: ":" :: "Nat" :: ts => .ok ((x,.scalar),ts)
  | _ => .error "expected a Nat or bounded String argument"

private structure Bind where
  args : List (String × Nat × Nat) := []
  env : Bindings
  arity : Nat := 0

private def bindArg (types : Catalog) (b : Bind) (arg : String × Input) : Except String Bind := do
  let (x,k) := arg
  fresh types b.env x
  let next := b.arity + k.width
  match k with
  | .scalar => return {b with env := (x,⟨.nat,.arg b.arity,false⟩) :: b.env, arity := next}
  | .text cap =>
    return ⟨(x,cap,b.arity) :: b.args,(x,⟨.text,.text "",false⟩) :: b.env,next⟩

/-- Power syntax is specialized only at the boundary. The exponent comes
    from the named parameter, never from a generator-supplied hint. -/
private def factor (types : Catalog) (b : Bind) :
    Tokens → Except String (Option Nat × Bind × Tokens)
  | "let" :: dst :: "=" :: x :: "*" :: "10" :: "^" :: y :: rest => do
    fresh types b.env dst
    let .arg a ← (← resolve b.env x).nat | throw "expected a Nat parameter"
    let .arg e ← (← resolve b.env y).nat | throw "expected a Nat exponent parameter"
    let expr := Expr.mul (.arg a) (.arg b.arity)
    return (some e,{b with arity := b.arity+1, env := (dst,⟨.nat,expr,false⟩) :: b.env},rest)
  | ts => .ok (none,b,ts)

private def clause (types : Catalog) (fields : List Field) (b : Bind) (calls : Nat)
    (ts : Tokens) : Parsing (List Rule × Bindings × Nat × Tokens) := do
  if let dst :: "=" :: src :: more := ts then
    if let some f := fields.find? (·.name == dst) then
      let some (cap,pos) := b.args.lookup src | throw "expected a String parameter"
      unless cap == f.capacity do throw "String capacity mismatch"
      return (f.assign pos,b.env,calls,more)
  simpleP types b.arity b.env calls ts

private def clauses (types : Catalog) (fields : List Field) :
    Nat → Bind → Nat → Tokens → Parsing (List Rule × Tokens)
  | 0,_,_,_ => throw "bounded method too long"
  | _+1,_,_,"}" :: rest => pure ([],rest)
  | n+1,b,calls,ts => do
    Work.step
    let (rules,env,calls,ts) ← clause types fields b calls ts
    let (tail,rest) ← clauses types fields n {b with env} calls ts
    return (rules ++ tail,rest)

private def action (d : Declarations) (fields : List Field) (name : String) (ts : Tokens) :
    Parsing (Action × Tokens) := do
  let (args,"{" :: more) ← arguments param ts | throw "expected parameter list and body"
  let b ← args.foldlM (m := Except String) (bindArg d.types) {env := d.env}
  let (power,b,more) ← if name == "constructor" then factor d.types b more else pure (none,b,more)
  let (rules,rest) ← clauses d.types fields 128 b 0 more
  let m : Method := {name, inputs := List.replicate b.arity .uint, output := .unit,
                     mutability := .nonpayable, body := rules}
  return (⟨m,args.map Prod.snd,power⟩,rest)

private def extensions (d : Declarations) (fields : List Field) : Nat → Tokens →
    Parsing (List (String × Field) × List Action × Tokens)
  | 0,_ => throw "too many dynamic methods"
  | n+1,ts => do
    if let "external" :: "view" :: name :: "(" :: ")" :: "=" :: x :: more := ts then
      if let some f := fields.find? (·.name == x) then
        fresh d.types d.env name
        let (rs,ws,rest) ← extensions d fields n more
        return ((name,f) :: rs,ws,rest)
    if let "external" :: name :: "(" :: x :: ":" :: "String" :: more := ts then
      fresh d.types d.env name
      let (m,more) ← action d fields name ("(" :: x :: ":" :: "String" :: more)
      let (rs,ws,rest) ← extensions d fields n more
      return (rs,m :: ws,rest)
    return ([],[],ts)

def parse (raw : List Nat) (interfaces : List (String × Interface)) : Except String Program := runParser do
  unless raw.length ≤ 16384 && decide (interfaces.map Prod.fst).Nodup do throw "invalid input"
  let "contract" :: name :: "{" :: more ← tokenize raw | throw "expected a contract"
  fresh {} [] name
  let (fields,env,more) ← strings 32 [] more
  let start : Contract := {name,scalars := fields.flatMap Field.keys,methods := []}
  let (d,"constructor" :: more) ← declarationsP {interfaces} 256 {spec := start,env} more
    | throw "expected constructor"
  if d.constructorSeen || d.linked then throw "duplicate initializer or unsupported link"
  let (boot,more) ← action d fields "constructor" more
  let (rs,ws,rest) ← extensions d fields 64 more
  let methods ← plainMethodsP d.types false d.env 256 rest
  let p := Program.mk {d.spec with methods} fields boot rs ws
  unless p.runtime.valid && p.creation.valid && decide (p.abi.functions.map (·.name)).Nodup do
    throw "invalid declaration, ABI or initialization"
  return p

structure Translation (raw : List Nat) (p : Program) (interfaces : List (String × Interface)) : Prop where
  decoded : (parse raw interfaces).toOption = some p

theorem Translation.unique {raw : List Nat} {p q : Program} {i : List (String × Interface)}
    (a : Translation raw p i) (b : Translation raw q i) : p = q :=
  Option.some.inj (a.decoded.symm.trans b.decoded)

end FormalEVM.DSL.Bounded
