import Hence.DSL.Source.Methods
import Hence.DSL.Source.Storage

/- Link values are supplied separately from declarations. The contract chooses
   which imported ABI and which level of evidence each endpoint requires.
   The linker must justify any claim of certification. -/
namespace Hence.DSL.Source

structure Imports where
  interfaces : List (String × Interface) := []
  links : List (String × Nat) := []
  /-- The base is a closed standalone declaration supplied as exact source bytes. -/
  base : Option (List Nat) := none
  /-- The host must install the four read-only frame values before admission. -/
  ambient : Bool := false
  deriving Repr, DecidableEq

def Imports.lookup (i : Imports) (name : String) : Except String Interface := do
  let some api := i.interfaces.lookup name | throw ("unknown ABI " ++ name)
  unless api.valid do throw ("invalid ABI " ++ name)
  return api

structure Declarations where
  spec : Contract
  types : Catalog := {}
  env : Bindings := []
  linked : Bool := false
  constructorSeen : Bool := false
  /-- Only scalar units and their factories lower checked writes.
      Other clients of the declaration parser reject this syntax. -/
  checked : Option (List String) := none
  ratio : Option Ratio := none

def Declarations.methodTypes (d : Declarations) : Catalog :=
  {d.types with ratioMinimum := d.ratio.isSome}

def Declarations.methods (d : Declarations) (ms : List (Method × Bool)) :
    Parsing (List (Method × Bool)) := do
  let ms ← match d.ratio with
    | some r => r.methods d.spec.invariants ms
    | none => pure ms
  Storage.methods (d.checked.getD []) ms

private def endpoint (i : Imports) (types : Catalog) (name api : String)
    (ts : Tokens) : Except String (Catalog × Tokens) := do
  let imported ← i.lookup api
  let (dep,ts) ← match ts with
    | "assumed" :: label :: more => do
      fresh {} [] label
      pure (Dependency.assumed label,more)
    | "certified" :: label :: more => do
      fresh {} [] label
      pure (Dependency.certified label,more)
    | _ => pure (Dependency.abi,ts)
  return ({types with endpoints := (name,imported,dep) :: types.endpoints}, ts)

private def columnKeys (env : Bindings) : Nat → Tokens → Except String (List Nat × Tokens)
  | 0,_ => .error "more than eight columns"
  | n+1,key :: sep :: rest => do
    let ⟨.address,.addr a,false⟩ ← resolve env key | throw "columns require address constants"
    if sep == "]" then return ([a],rest)
    unless sep == "," do throw "expected , or ]"
    let (ks,ts) ← columnKeys env n rest
    if ks.contains a then throw "duplicate column address"
    return (a :: ks,ts)
  | _,_ => .error "expected nonempty list of addresses"

private def fields (types : Catalog) (env : Bindings) (entity : String) : Nat → Tokens →
    Except String (List String × Catalog × Tokens)
  | 0,_ => .error "too many fields"
  | _+1,"}" :: ts => .ok ([],types,ts)
  | n+1,x :: "[" :: ts => do
    fresh types env x
    let (ks,":" :: "UInt" :: more) ← columnKeys env 8 ts | throw "expected indexed field of type UInt"
    if (types.columns.lookup (entity,x)).isSome then throw "repeated indexed field"
    let types := {types with columns := ((entity,x),ks) :: types.columns}
    let (xs,types,rest) ← fields types env entity n more
    if xs.contains x then throw "repeated field"
    return (ks.map (columnName entity x) ++ xs,types,rest)
  | n+1,x :: ":" :: "UInt" :: ts => do
    fresh types env x
    let (xs,types,rest) ← fields types env entity n ts
    if (types.columns.lookup (entity,x)).isSome then throw "repeated field"
    return (x :: xs,types,rest)
  | _,_ => .error "expected a field of type UInt or }"

private def links (i : Imports) (types : Catalog) : Nat → Bindings → Tokens →
    Except String (Bindings × Tokens)
  | 0,env,"}" :: ts => .ok (env,ts)
  | n+1,env,x :: ":" :: t :: ts => do
    fresh types env x
    let some a := i.links.lookup x | throw ("missing address for " ++ x)
    unless a < 2^160 do throw ("address out of range for " ++ x)
    let k ← kind types t
    unless k.wire == .address do throw "links must have address or entity type"
    links i types n ((x,⟨k,.addr a,false⟩) :: env) ts
  | _,_,_ => .error "link declarations and supplied addresses must match exactly"

private def errorTy : Tokens → Except String (Ty × Tokens)
  | "address" :: ts => .ok (.address,ts)
  | "UInt" :: ts => .ok (.uint,ts)
  | "bool" :: ts => .ok (.bool,ts)
  | _ => .error "expected error argument type"

/-- A constant is computed in a pure context without call or state variables.
    Reject undefined operations, even in unused constants. -/
private def constant (d : Declarations) (name : String) (ts : Tokens) :
    Parsing (Bindings × Tokens) := do
  fresh d.types d.env name
  if let token :: rest := ts then
    if let '0' :: 'x' :: digits := token.toList then
      unless digits.length == 40 && digits.all Char.isHexDigit do throw "expected 40 hex address digits"
      let a := digits.foldl (fun n c =>
        16*n + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0
      return ((name,⟨.address,.addr a,false⟩) :: d.env,rest)
  let (v,rest) ← valueP d.types d.env ts
  let e ← v.nat
  unless e.typeOf {contract := d.spec,mutability := .pure} == some .uint do
    throw ("non-constant expression for " ++ name)
  let some n := e.eval {} | throw ("undefined constant " ++ name)
  -- Keep a folded value within the size attained by a literal power.
  -- This also bounds repeated squaring across constant declarations.
  unless n >>> constantBits == 0 do throw s!"constant exceeds {constantBits} bits"
  return ((name,⟨.nat,.lit n,false⟩) :: d.env,rest)

/-- Bind and typecheck a definition at declaration time, independent of
    the caller's environment. Earlier formulas may be used in the body. -/
private def formula (d : Declarations) (name : String) (ts : Tokens) :
    Parsing (Catalog × Tokens) := do
  fresh d.types d.env name
  let (ps,"=" :: ts) ← arguments (parameter d.types) ts | throw "expected formula(...) = expression"
  unless ps.all (fun p => !p.storage && p.kind == .nat && p.name != name) do
    throw "expected distinct UInt parameters for formula"
  let env ← parameters d.types d.env ps false
  let (v,rest) ← valueP d.types env ts
  let f ← Formula.declare ps.length (← v.nat)
  return ({d.types with formulas := (name,f) :: d.types.formulas},rest)

/-- Both directions matter. For distinct literal branches an iff for
    each value excludes every third value, even for an unchecked state. -/
def choice (lhs p : Expr) (a b : Nat) : List Invariant :=
  if a = b then [.holds (.eq lhs (.lit a))]
  else [.holds (.eq (.eq lhs (.lit a)) p),.holds (.ne (.eq lhs (.lit b)) p)]

private def conditional (d : Declarations) (target : String) (ts : Tokens) :
    Parsing (List Invariant × Tokens) := do
  let lhs ← resolve d.env target
  unless lhs.writable do throw "expected a state variable"
  let (p,"then" :: ts) ← conditionP d.types d.env ts | throw "expected then"
  let (x,"else" :: ts) ← atom d.types d.env ts | throw "expected else"
  let (y,rest) ← atom d.types d.env ts
  unless lhs.kind == x.kind && x.kind == y.kind do throw "invariant branches have incompatible types"
  let (.lit a,.lit b) := (x.expr,y.expr) | throw "expected two word literals"
  return (choice lhs.expr p a b,rest)

/-- Parse declarations in source order. An entity registers its own field
    names and a relation specifies its two domains. Neither is inferred from
    the first use. Omitted writes inherit the zero initial state. -/
def declarationsP (i : Imports) : Nat → Declarations → Tokens →
    Parsing (Declarations × Tokens)
  | 0,_,_ => throw "too many declarations"
  | n+1,d,ts => do
    let c := d.spec
    let types := d.types
    match ts with
    | "state" :: _ =>
      let (xs,as,words,env,ts) ← stateFields types (n+1) d.env ts
      if d.checked.isNone && !words.isEmpty then
        throw "uint256 state requires the scalar contract profile"
      let checked := d.checked.map (· ++ words)
      let spec := {c with scalars := c.scalars ++ xs,addresses := c.addresses ++ as}
      declarationsP i n {d with spec,env,checked} ts
    | "curve" :: name :: ts =>
      let (types,rest) ← Curve.declare types d.env name ts
      declarationsP i n {d with types} rest
    | "formula" :: name :: ts =>
      let (types,rest) ← formula d name ts
      declarationsP i n {d with types} rest
    | "const" :: name :: "=" :: ts =>
      let (env,rest) ← constant d name ts
      declarationsP i n {d with env} rest
    | "entity" :: name :: "(" :: "owner" :: ":" :: "address" :: ")" :: ts =>
      fresh types d.env name
      let (types,"{" :: ts) ← (match ts with
        | "using" :: api :: more => endpoint i types name api more
        | _ => pure (types,ts)) | throw "expected entity fields"
      let (fs,types,rest) ← fields types d.env name 65 ts
      if fs.length > 64 then throw "more than 64 entity fields"
      if fs.isEmpty then throw "entity must have at least one field"
      let types := {types with entities := (name,fs) :: types.entities}
      declarationsP i n {d with types,spec := {c with fields := c.fields ++ fs}} rest
    | "endpoint" :: name :: "using" :: api :: ts =>
      fresh types d.env name
      let (types,rest) ← endpoint i types name api ts
      let types := {types with entities := (name,[]) :: types.entities}
      declarationsP i n {d with types} rest
    | "links" :: ts =>
      if d.linked then throw "duplicate links"
      let (distinct,"{" :: ts) := (match ts with
        | "distinct" :: more => (true,more)
        | _ => (false,ts)) | throw "expected link declarations"
      if distinct && !decide (i.links.map Prod.snd).Nodup then throw "link addresses must differ"
      let (env,rest) ← links i types i.links.length d.env ts
      declarationsP i n {d with env,linked := true} rest
    | "relation" :: name :: "(" :: a :: "," :: b :: ")" :: ":" :: "UInt" :: ts =>
      fresh types d.env name
      unless [a,b].all (fun x => (types.entities.lookup x).any (!·.isEmpty)) do
        throw "expected two declared entities as relation domains"
      let types := {types with relations := (name,a,b) :: types.relations}
      declarationsP i n {d with types,spec := {c with relations := c.relations ++ [name]}} ts
    | "invariant" :: target :: "==" :: "if" :: more =>
      let (inv,rest) ← conditional d target more
      declarationsP i n {d with spec := {c with invariants := c.invariants ++ inv}} rest
    | "invariant" :: "nondecreasing" :: more =>
      if d.checked.isNone || d.ratio.isSome || !c.methods.isEmpty then
        throw "expected one ratio invariant on a scalar contract without inherited methods"
      let (r,rest) ← Ratio.parse types d.env more
      declarationsP i n {d with ratio := some r} rest
    | "invariant" :: more =>
      let (inv,rest) ← invariantP types d.env more
      declarationsP i n {d with spec := {c with invariants := c.invariants ++ [inv]}} rest
    | "event" :: _ =>
      let (es,rest) ← events (n+1) ts
      declarationsP i n {d with spec := {c with events := c.events ++ es}} rest
    | "error" :: name :: more =>
      fresh {} [] name
      let (args,rest) ← arguments errorTy more
      declarationsP i n {d with spec := {c with errors := c.errors ++ [⟨name,args⟩]}} rest
    | "constructor" :: "(" :: ")" :: "{" :: ts =>
      if d.constructorSeen then throw "duplicate constructor"
      let b ← blockP types d.env 0 64 d.env [] 0 ts
      if b.result.isSome then throw "constructor cannot return a value"
      let body ← Storage.checked (d.checked.getD []) b.rules (creation := true)
      let creation := if c.transient then guardCalls body else body
      declarationsP i n {d with constructorSeen := true,spec := {c with creation}} b.rest
    | _ => return (d,ts)

def declarations (i : Imports) (fuel : Nat) (d : Declarations) (ts : Tokens) :=
  runParser (declarationsP i fuel d ts)

end Hence.DSL.Source
