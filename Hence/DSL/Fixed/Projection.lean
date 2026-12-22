import Hence.DSL.Checked
import Hence.DSL.Fixed.Protocol
import Hence.DSL.Fixed.IndexedAction
import Hence.DSL.Fixed.VectorAction
import Hence.DSL.Source.Methods

namespace Hence.DSL.Fixed

def ScalarValue : Atom → Type
  | .bool => Bool
  | _ => Nat

/-- Scalar surface of an imported model. A getter never grants write access.
    An explicit setter permits guarded writes of the declared type. -/
structure Projection (σ : Type) where
  field : String
  output : Atom
  access : σ → ScalarValue output
  write : Option (σ → Nat → σ) := none

namespace Projection
variable {σ : Type}

@[simp] def read (v : Projection σ) (s : σ) : Nat :=
  match v with
  | ⟨_,.bool,f,_⟩ => if (show Bool from f s) then 1 else 0
  | ⟨_,.uint,f,_⟩ => f s
  | ⟨_,.address,f,_⟩ => f s
  | ⟨_,.int128,f,_⟩ => f s

def bindings (schema : List (Projection σ)) : Source.Bindings :=
  schema.map fun v =>
    let k := match v.output with
      | .address => Source.Kind.address
      | .bool => .bool
      | _ => .nat
    (v.field,⟨k, .scalar v.field, v.write.isSome⟩)

private def lookupField (schema : List (Projection σ)) (name : String) :
    Except String (Projection σ) := do
  let [v] := schema.filter (·.field == name)
    | throw s!"unknown or ambiguous scalar field {name}"
  return v

/- Scalar actions in an imported module can publish several fields and a log.
    Tests and right hand sides all read the entry state. Only a successful
    checked expression can supply a shared intermediate value. -/
structure ModulePolicy (σ : Type) where
  constants : List (String × Nat)
  add : Nat → Nat → Option Nat
  /-- A shared read may fail, but has neither an external continuation nor writes. -/
  reads : List (String × (σ → Context → Option Nat)) := []

-- Unspellable in the source. Mark the call until its checked let is bound.
private def marker (name : String) := "$read:" ++ name

private def ModulePolicy.catalog (p : ModulePolicy σ) : Source.Catalog :=
  { formulas := p.reads.map fun (name,_) => (name,⟨0,.scalar (marker name)⟩) }

namespace Publish
private abbrev Read (σ : Type) := σ → Context → List Nat → Nat → Nat

private structure Guard where
  p : Prop
  inst : Decidable p

private def Guard.join (a b : Guard) : Guard :=
  letI := a.inst
  letI := b.inst
  ⟨a.p ∧ b.p,inferInstance⟩

private def Guard.all : List Guard → Guard
  | [] => ⟨True, inferInstance⟩
  | [g] => g
  | g :: rest => g.join (Guard.all rest)

private abbrev Test (σ : Type) := σ → Context → List Nat → Nat → Guard
private abbrev Update (σ : Type) := (σ → Nat → σ) × Read σ

private def reader (schema : List (Projection σ)) (arity : Nat)
    (checked : Option DSL.Expr) (e : DSL.Expr) : Except String (Read σ) := do
  if checked = some e then return fun _ _ _ value => value
  match e with
  | .lit n =>
    unless Atom.uint.accepts n do throw "literal outside uint256"
    return fun _ _ _ _ => n
  | .sender => return fun _ msg _ _ => msg.sender
  | .arg i =>
    unless i < arity do throw "unbound argument"
    return fun _ _ args _ => args[i]?.getD 0
  | .scalar "$timestamp" => return fun _ msg _ _ => msg.time
  | .scalar field =>
    let v ← lookupField schema field
    unless v.output = .uint ∨ v.output = .address do throw "expected UInt or address"
    return fun s _ _ _ => v.read s
  | _ => throw "expected a scalar, argument or checked result"

private abbrev Scalar (σ : Type) := DSL.Expr → Except String (Read σ)
private abbrev Calc (σ : Type) := σ → Context → List Nat → Nat → Option Nat
private abbrev Body (σ : Type) := σ → Context → List Nat → Nat → Flow (Result σ)
private abbrev Step (σ : Type) := Body σ → Body σ

private def arithmetic (policy : ModulePolicy σ) (read : Scalar σ) (e : DSL.Expr) :
    Except String (Calc σ) := do
  let (op,a,b) ← match e with
    | .add a b => pure (policy.add,a,b)
    | .mul a b => pure (Checked.mul,a,b)
    | _ => throw "expected checked addition or multiplication"
  let (x,y) := (← read a, ← read b)
  return fun s msg args t => op (x s msg args t) (y s msg args t)

private def bindValue (opValue : Calc σ) : Step σ :=
  fun next s msg args t => do
    let value ← opValue s msg args t
    next s msg args value

private def compare (read : Scalar σ) (cond : DSL.Expr) : Except String (Test σ) := do
  match cond with
  | .eq a b =>
    let (x,y) := (← read a, ← read b)
    return fun s msg args t => ⟨x s msg args t = y s msg args t,inferInstance⟩
  | .le a b =>
    let (x,y) := (← read a, ← read b)
    return fun s msg args t => ⟨x s msg args t ≤ y s msg args t,inferInstance⟩
  | .lt a b =>
    let (x,y) := (← read a, ← read b)
    return fun s msg args t => ⟨x s msg args t < y s msg args t,inferInstance⟩
  | _ => throw "expected ==, < or <="

-- Merge only adjacent total comparisons. Arithmetic is checked in source
-- order, and a failed check cannot evaluate a later read or the other arm.
private def total (tests : List (Test σ)) : Step σ :=
  if tests.isEmpty then id else fun next s msg args t => do
    let g := Guard.all (tests.map fun test => test s msg args t)
    @require g.p g.inst
    next s msg args t

private def bound (p : ModulePolicy σ) (read : Scalar σ) (cond : DSL.Expr) :
    Except String (Step σ) := do
  let .le lhs rhs := cond | throw "expected an inclusive bound"
  if let .ok opValue := arithmetic p read lhs then
    let limit ← read rhs
    return fun next s msg args t => do
      let n ← opValue s msg args t
      require (n ≤ limit s msg args t)
      next s msg args t
  let limit ← read lhs
  let opValue ← arithmetic p read rhs
  return fun next s msg args t => do
    let n ← opValue s msg args t
    require (limit s msg args t ≤ n)
    next s msg args t

-- Keep the control-flow boundary opaque only while normalizing parser data.
def choose (x y : Nat) (yes no : Unit → Flow (Result σ)) : Flow (Result σ) :=
  if x ≤ y then yes () else no ()

-- At most one final pair of complementary guarded bounds. This keeps
-- normalization linear while preserving the continuation on both paths.
private def guards (p : ModulePolicy σ) (read : Scalar σ) (pending : List (Test σ)) :
    List Rule → Except String (Step σ)
  | [] => pure (total pending.reverse)
  | ⟨[],.require cond none⟩ :: rest => do
    match compare read cond with
    | .ok test => guards p read (test :: pending) rest
    | .error _ =>
      return total pending.reverse ∘ (← bound p read cond) ∘ (← guards p read [] rest)
  | [⟨[.le a b],.require yes none⟩,⟨[.lt c d],.require no none⟩] => do
    unless c == b && d == a do throw "expected complementary conditions"
    let (x,y) := (← read a, ← read b)
    let (up,down) := (← bound p read yes, ← bound p read no)
    return total pending.reverse ∘ fun next s msg args t =>
      choose (x s msg args t) (y s msg args t)
        (fun _ => up next s msg args t) (fun _ => down next s msg args t)
  | _ => throw "unsupported conditional or typed require"

private def run (steps : Step σ) (updates : List (Update σ)) (event : Fixed.Event)
    (values : List (Read σ)) (s : σ) (msg : Context) (args : List Nat) : Flow (Result σ) :=
  let finish : Body σ := fun s msg args t => pure {
    state := updates.foldl (fun r (put,get) => put r (get s msg args t)) s
    logs := [⟨event, values.map fun get => get s msg args t⟩] }
  steps finish s msg args 0

private inductive Input where
  | amount | account

private def inputs : Ty → Except String Input
  | .uint => pure .amount
  | .address => pure .account
  | _ => throw "expected UInt or address"

private def fields : List Input → List Field
  | [] => []
  | .amount :: xs => .scalar .uint :: fields xs
  | .account :: xs => .scalar .address :: fields xs

private def curry {α : Type} : (xs : List Input) → (List Nat → α) → Args (fields xs) α
  | [], f => f []
  | .amount :: xs, f => fun x => curry xs fun rest => f (x :: rest)
  | .account :: xs, f => fun x => curry xs fun rest => f (x :: rest)

def endpoint (name : String) (xs : List Input)
    (f : σ → Context → List Nat → Flow (Result σ)) : Endpoint σ :=
  action name (fields xs) fun s msg => curry xs (f s msg)

def parse (policy : ModulePolicy σ) (schema : List (Projection σ)) (events : List Fixed.Event)
    (m : Method) : Except String (Endpoint σ) := do
  unless m.mutability = .nonpayable ∧ m.output = .unit do throw "expected a nonpayable action"
  let ⟨[],.require (.eq .sender (.scalar who)) none⟩ :: _ := m.body
    | throw "expected an authority check"
  unless (← lookupField schema who).output = .address do throw "expected address authority"
  let raw := reader schema m.inputs.length none
  let isTest := fun r : Rule => match r.clause with
    | .require .. => true
    | _ => false
  let (before,rest) := m.body.span isTest
  let pre ← guards policy raw [] before
  let (checked,first,rest) ← match rest with
    | ⟨[],.check e⟩ :: tail => do
      let opValue : Calc σ ← match e with
        | .scalar field => do
          let [(_,f)] := policy.reads.filter (fun (name,_) => marker name == field)
            | throw "expected a registered checked read"
          pure (fun s msg _ _ => f s msg)
        | _ => arithmetic policy raw e
      pure (some e, pre ∘ bindValue opValue, tail)
    | _ => pure (none,pre,rest)
  let read := reader schema m.inputs.length checked
  let (after,rest) := rest.span isTest
  let post ← guards policy read [] after
  let ⟨[],.emit notice⟩ :: writes := rest.reverse | throw "expected a final event"
  let [event] := events.filter (·.name == notice.name) | throw s!"unknown event {notice.name}"
  unless fields (← notice.inputs.mapM inputs) = event.inputs.map Prod.fst ∧
      notice.args.length = event.inputs.length do throw s!"wrong arguments for {notice.name}"
  if writes.isEmpty then throw "expected at least one assignment"
  let changes ← writes.reverse.mapM fun r => do
    let ⟨[],.write (.scalar target) (.assign rhs)⟩ := r | throw "expected a scalar assignment"
    let dest ← lookupField schema target
    let some put := dest.write | throw s!"cannot assign {target}"
    unless dest.output = .uint ∨ dest.output = .address do throw "expected UInt or address"
    return (target,put,← read rhs)
  let names := changes.map Prod.fst
  unless names.eraseDups.length = names.length do throw "duplicate assignment"
  return endpoint m.name (← m.inputs.mapM inputs)
    (run (first ∘ post) (changes.map Prod.snd) event (← notice.args.mapM read))

end Publish

/-- Translate a single credit with a sender guard and an active proposal.
    The optional upper bound is a rule of the source, separate from the
    checked addition. An emitted sum reuses that same addition. -/
private def credit (name : String) (authority current : σ → Nat) (put : σ → Nat → σ)
    (limit : Option Nat) (event : Option Fixed.Event) : Endpoint σ :=
  match limit with
  | none =>
    action name [.scalar .uint] fun s msg amount => (show Flow (Result σ) from do
      require (msg.sender = authority s ∧ 0 < current s ∧ 0 < amount)
      let value ← Checked.add (current s) amount
      return {state := put s value, logs := event.toList.map fun e => ⟨e,[value,amount]⟩})
  | some bound =>
    action name [.scalar .uint] fun s msg amount => (show Flow (Result σ) from do
      require (msg.sender = authority s ∧ 0 < current s ∧ 0 < amount ∧ amount ≤ bound)
      let value ← Checked.add (current s) amount
      return {state := put s value, logs := event.toList.map fun e => ⟨e,[value,amount]⟩})

private def eventOf (e : DSL.Event) : Except String Fixed.Event := do
  unless e.inputs = [.uint,.uint] ∧ e.indexed = [true,false] do
    throw s!"expected event {e.name}(indexed UInt, UInt)"
  return ⟨e.name,[(.scalar .uint,true),(.scalar .uint,false)]⟩

private def emission (events : List Fixed.Event) (field : String) :
    List Rule → Except String (Option Fixed.Event)
  | [] => return none
  | [⟨[],.emit ⟨name,[.uint,.uint],[.add (.scalar x) (.arg 0),.arg 0]⟩⟩] => do
    let [event] := events.filter (·.name == name)
      | throw s!"unknown or ambiguous event {name}"
    unless event.inputs == [(.scalar .uint,true),(.scalar .uint,false)] do
      throw s!"expected event {name}(indexed UInt, UInt)"
    unless field = x do throw "event sum must use the updated field"
    return some event
  | _ => throw "expected an optional event with the sum and increment"

private def endpoint (schema : List (Projection σ)) (events : List Fixed.Event)
    (m : Method) : Except String (Endpoint σ) := do
  if m.mutability = .view then
    let .scalar field := m.result | throw "expected a scalar view"
    let v ← lookupField schema field
    unless m.inputs.isEmpty && m.body.isEmpty do throw "expected a direct scalar view"
    return query m.name [] v.output fun s _ => show Flow Nat from pure (v.read s)
  if m.mutability = .nonpayable ∧ m.inputs = [] ∧ m.output = .unit then
    let ⟨[],.require (.eq .sender (.scalar who)) none⟩ :: rest := m.body
      | throw s!"expected an authority check in {m.name}"
    let auth ← lookupField schema who
    unless auth.output = .address do throw "expected address authority"
    let (deadline,rest) := match rest with
      | ⟨[],.require (.lt (.scalar "$timestamp") (.scalar field)) none⟩ :: tail => (some field,tail)
      | _ => (none,rest)
    let [⟨[],.write (.scalar target) (.assign rhs)⟩] := rest
      | throw s!"expected a single assignment in {m.name}"
    let dest ← lookupField schema target
    let some put := dest.write | throw s!"cannot assign {target}"
    let value ← match dest.output, rhs with
      | .uint, .lit 0 => do
        unless deadline.isNone do throw "unexpected deadline on reset"
        pure 0
      | .bool, .boolean b => pure (if b then 1 else 0)
      | _, _ => throw "expected a reset or a boolean literal"
    if let some field := deadline then
      let limit ← lookupField schema field
      unless limit.output = .uint do throw "expected UInt deadline"
      return action m.name [] fun s msg => show Flow (Result σ) from do
        require (msg.sender = auth.read s ∧ msg.time < limit.read s)
        return {state := put s value}
    return action m.name [] fun s msg => show Flow (Result σ) from do
      require (msg.sender = auth.read s)
      return {state := put s value}
  unless m.mutability = .nonpayable ∧ m.inputs = [.uint] ∧ m.output = .unit do
    throw s!"expected one UInt argument and no return value in {m.name}"
  let ⟨[],.require (.eq .sender (.scalar who)) none⟩ ::
      ⟨[],.require (.lt (.lit 0) (.scalar field)) none⟩ ::
      ⟨[],.require (.lt (.lit 0) (.arg 0)) none⟩ :: rest := m.body
    | throw s!"expected authority, pending value and positive increment in {m.name}"
  let (limit,rest) := match rest with
    | ⟨[],.require (.le (.arg 0) (.lit bound)) none⟩ :: more => (some bound,more)
    | _ => (none,rest)
  let ⟨[],.write (.scalar target) (.credit (.arg 0))⟩ :: tail := rest
    | throw s!"expected a single credit in {m.name}"
  unless field = target do throw "guard and credit must use the same field"
  let auth ← lookupField schema who
  let dest ← lookupField schema target
  let some put := dest.write | throw s!"cannot increase {target}"
  unless auth.output = .address ∧ dest.output = .uint do throw "invalid field types"
  return credit m.name auth.read dest.read put limit (← emission events target tail)

structure Extension (σ : Type) where
  methods : List (Endpoint σ)
  events : List Fixed.Event

/-- An imported fixed-size collection exports its element type and length.
    Only the indexed read is available to the source. -/
structure Indexed (σ : Type) where
  field : String
  output : Atom
  length : Nat
  read : σ → Nat → Nat

/-- An update capability adds a setter to a named projection. The collection
    length, readers and types are fixed by the same schema as the getters. -/
structure Actions (σ : Type) where
  column : String
  put : σ → Nat → Nat → σ
  disabled : String
  values : List String
  calls : List (IndexedAction.Call σ)

private def Actions.resolve (a : Actions σ) (schema : List (Projection σ))
    (arrays : List (Indexed σ)) (env : Source.Bindings)
    (reads : List (String × (σ → Context → Option Nat))) :
    Except String (IndexedAction.Library σ) := do
  let [col] := arrays.filter (·.field == a.column)
    | throw s!"unknown or ambiguous column {a.column}"
  unless col.output == .uint && col.length > 0 && col.length ≤ 2^127 do
    throw "expected a UInt collection indexed by nonnegative int128"
  let ⟨_,.bool,flag,_⟩ ← lookupField schema a.disabled
    | throw "expected a boolean pause flag"
  unless a.values.eraseDups.length == a.values.length do throw "duplicate action field"
  let values ← a.values.mapM fun x => do
    let ⟨_,.uint,get,_⟩ ← lookupField schema x | throw s!"expected UInt field {x}"
    return (x,get)
  let calls := a.calls ++ reads.map fun (name,get) =>
    ⟨name,[],.word,fun s msg => show Flow Nat from liftM (get s msg)⟩
  let names := calls.map (·.name)
  unless names.eraseDups.length == names.length do throw "duplicate action operation"
  for x in names do
    if (env.lookup x).isSome then throw s!"action operation shadows {x}"
  return ⟨col.field,col.length,col.read,a.put,a.disabled,flag,values,calls⟩

def Indexed.getter (v : Indexed σ) (name : String) : Endpoint σ :=
  query name [.scalar .uint] v.output fun s _ i => show Flow Nat from do
    require (i < v.length)
    return v.read s i

private def indexed? (arrays : List (Indexed σ)) (env : Source.Bindings)
    (ts : Source.Tokens) : Except String (Option (Endpoint σ × Source.Tokens)) := do
  let "view" :: name :: "(" :: x :: ":" :: "UInt" :: tail := ts | return none
  let tail := match tail with
    | "@" :: "uint256" :: rest => rest
    | rest => rest
  let ")" :: "=" :: field :: "[" :: i :: "]" :: rest := tail | return none
  Source.fresh {} [] name
  Source.fresh {} env x
  unless x == i do throw s!"expected {x} as index of {field}"
  let [v] := arrays.filter (·.field == field) | throw s!"unknown or ambiguous collection {field}"
  return some (v.getter name,rest)

/-- Named endpoint blocks of the imported model. Each must appear exactly
    once in the source. Their order in this table has no ABI significance. -/
abbrev Blocks (σ : Type) := List (String × List (Endpoint σ))

/-- A library view has a typed ABI prefix and optional static arguments.
    Configuration specializes the function before any runtime input is decoded.
    The body cannot emit an event or replace the host state. -/
structure LibraryView (σ : Type) where
  name : String
  inputs : List Field
  config : List Field
  output : Atom
  body : Args config (σ → Context → Args inputs (Flow Nat))

namespace Wire
private def scalar : Source.Tokens → Except String (Field × Source.Tokens)
  | "Int" :: "@" :: "int128" :: ts => pure (.scalar .int128,ts)
  | "UInt" :: "@" :: "uint256" :: ts => pure (.scalar .uint,ts)
  | "UInt" :: ts => pure (.scalar .uint,ts)
  | "address" :: ts => pure (.scalar .address,ts)
  | "bool" :: ts => pure (.scalar .bool,ts)
  | _ => throw "expected an ABI type"

private def abiType (tokens : Source.Tokens) : Except String (Field × Source.Tokens) := do
  let (field,rest) ← scalar tokens
  let "[" :: size :: "]" :: tail := rest | return (field,rest)
  let .scalar kind := field | throw "expected a scalar element type"
  let n ← Source.literal size
  unless 0 < n do throw "an ABI array must have positive length"
  -- Still symbolic here. Only a match with the imported signature enables decoding.
  return (.vector kind n,tail)

private def component (ts : Source.Tokens) : Except String ((Field × Bool) × Source.Tokens) := do
  let (indexed,ts) := match ts with
    | "indexed" :: rest => (true,rest)
    | _ => (false,ts)
  let (field,ts) ← abiType ts
  return ((field,indexed),ts)

def declarations : Nat → Source.Tokens → Except String (List Fixed.Event × Source.Tokens)
  | 0, _ => throw "too many event declarations"
  | n+1, "event" :: name :: ts => do
    Source.fresh {} [] name
    let (args,ts) ← Source.arguments component ts
    let e : Fixed.Event := ⟨name,args⟩
    unless e.valid do throw s!"invalid indexed fields in {name}"
    let (es,rest) ← declarations n ts
    if es.any (·.name == name) then throw s!"duplicate event {name}"
    return (e :: es,rest)
  | _, ts => pure ([],ts)
end Wire

namespace LibraryView
private def parameter : Source.Tokens → Except String ((String × Field) × Source.Tokens)
  | x :: ":" :: ts => do
    let (field,tail) ← Wire.abiType ts
    return ((x,field),tail)
  | _ => throw "expected a typed parameter"

private def argument : Source.Tokens → Except String (String × Source.Tokens)
  | x :: ts => pure (x,ts)
  | [] => throw "expected an argument"

private def constant : Field → String → Except String Nat
  | .scalar .bool, "true" => pure 1
  | .scalar .bool, "false" => pure 0
  | .scalar .uint, x => do
    let n ← Source.literal x
    unless Atom.uint.accepts n do throw "expected a uint256 literal"
    return n
  | _, _ => throw "expected a matching bool or UInt literal"

def parse? (library : List (LibraryView σ)) (env : Source.Bindings)
    (ts : Source.Tokens) : Except String (Option (Endpoint σ × Source.Tokens)) := do
  let "view" :: name :: rest := ts | return none
  let ")" :: "=" :: _ :: "(" :: _ := rest.dropWhile (· != ")") | return none
  let (ps,"=" :: fn :: args) ← Source.arguments parameter rest
    | throw "expected a library view application"
  let [f] := library.filter (·.name == fn) | throw s!"unknown or ambiguous library view {fn}"
  Source.fresh {} [] name
  let mut scope := env
  for (x,_) in ps do
    Source.fresh {} scope x
    if x == fn then throw s!"parameter shadows {fn}"
    scope := (x,⟨.nat,.lit 0,false⟩) :: scope
  unless ps.map Prod.snd == f.inputs do throw s!"wrong parameter types for {fn}"
  let (xs,more) ← Source.arguments argument args
  unless xs.take ps.length == ps.map Prod.fst && xs.length == ps.length + f.config.length do
    throw s!"pass each parameter to {fn} once in order, followed by its constants"
  let cfg ← (f.config.zip (xs.drop ps.length)).mapM fun (t,x) => constant t x
  let row := query name f.inputs f.output (applyArgs f.config f.body cfg)
  return some (row,more)
end LibraryView

/-- Per-index capabilities of a fixed collection. Reads observe the entry
    state. A write gathers every reply before publishing a single column. -/
structure Column (σ : Type) where
  field : String
  carrier : Type
  get : σ → carrier
  set : carrier → Nat → Nat → carrier
  put : σ → carrier → σ

structure Series (σ : Type) where
  domain : String
  reads : List (String × (σ → Context → Nat → Flow Nat))
  sends : List (String × (σ → Context → Nat → Nat → Flow Unit))
  writes : List (Column σ)

namespace Series

private def visit (f : Nat → Flow Unit) : Nat → Nat → Flow Unit
  | 0, _ => pure ()
  | 1, i => f i
  | n+2, i => do f i; visit f (n+1) (i+1)

private def gather {α : Type} (read : Nat → Flow Nat) (set : α → Nat → Nat → α) :
    Nat → Nat → α → Flow α
  | 0, _, a => pure a
  | n+1, i, a => do
    let x ← read i
    gather read set n (i+1) (set a i x)

def endpoint (name : String) (owner : σ → Nat)
    (body : σ → Context → Flow (Result σ)) : Endpoint σ :=
  action name [] fun s msg => show Flow (Result σ) from do
    require (msg.sender = owner s)
    body s msg

private def sendEach (name : String) (owner : σ → Nat) (length : Nat)
    (read : σ → Context → Nat → Flow Nat) (send : σ → Context → Nat → Nat → Flow Unit) :
    Endpoint σ :=
  endpoint name owner fun s msg => do
    visit (fun i => do
      let x ← read s msg i
      if x > 0 then send s msg i x) length 0
    pure {state := s}

private def setEach (name : String) (owner : σ → Nat) (length : Nat)
    (read : σ → Context → Nat → Flow Nat) (col : Column σ) : Endpoint σ :=
  endpoint name owner fun s msg => do
    let xs ← gather (read s msg) col.set length 0 (col.get s)
    pure {state := col.put s xs}

private def localName (env : Source.Bindings) (reserved : List String) (x : String) :
    Except String Unit := do
  Source.fresh {} env x
  if x == "for" || x == "in" || reserved.contains x then throw s!"shadowed series name {x}"

def parse? (series : List (Series σ)) (schema : List (Projection σ))
    (arrays : List (Indexed σ)) (env : Source.Bindings) (ts : Source.Tokens) :
    Except String (Option (Endpoint σ × Source.Tokens)) := do
  let name :: "(" :: ")" :: "{" :: "require" :: "msg" :: "." :: "sender" :: "==" ::
      auth :: "for" :: i :: "in" :: domain :: "{" :: body := ts | return none
  Source.fresh {} [] name
  let a ← lookupField schema auth
  unless a.output == .address do throw "expected an address for series authorization"
  let [spec] := series.filter (·.domain == domain) | throw s!"unknown or ambiguous series {domain}"
  let [src] := arrays.filter (·.field == domain) | throw s!"unknown or ambiguous collection {domain}"
  let names := spec.reads.map Prod.fst ++ spec.sends.map Prod.fst
  unless names.eraseDups.length == names.length do throw "ambiguous series operation"
  localName env names i
  match body with
  | "let" :: x :: "=" :: f :: "(" :: j :: ")" ::
      "if" :: y :: ">" :: "0" :: "{" :: op :: "(" :: k :: "," :: z :: ")" ::
      "}" :: "}" :: "}" :: rest =>
    localName env (i :: names) x
    unless i == j && i == k && x == y && x == z do throw "expected the same index and amount"
    let [(_,read)] := spec.reads.filter (·.1 == f) | throw s!"unknown or ambiguous read {f}"
    let [(_,send)] := spec.sends.filter (·.1 == op) | throw s!"unknown or ambiguous send {op}"
    return some (sendEach name a.read src.length read send,rest)
  | field :: "[" :: j :: "]" :: "=" :: f :: "(" :: k :: ")" :: "}" :: "}" :: rest =>
    unless i == j && i == k do throw "expected the loop index on both sides"
    let [(_,read)] := spec.reads.filter (·.1 == f) | throw s!"unknown or ambiguous read {f}"
    let [col] := spec.writes.filter (·.field == field) | throw s!"unknown or ambiguous write {field}"
    let [dst] := arrays.filter (·.field == field) | throw s!"unknown or ambiguous collection {field}"
    unless dst.output == .uint && dst.length == src.length do throw "expected a matching UInt column"
    return some (setEach name a.read src.length read col,rest)
  | _ => throw "expected an indexed assignment or conditional payment"
end Series

/-- Share the expansion budget across external methods and inclusions. -/
private def additional (schema : List (Projection σ)) (arrays : List (Indexed σ))
    (library : List (LibraryView σ)) (policy : Option (ModulePolicy σ))
    (series : List (Series σ)) (actions : Option (IndexedAction.Library σ)) (vectors : Option (VectorAction.Library σ))
    (env : Source.Bindings) (events : List Fixed.Event) (blocks : Blocks σ) :
    Nat → Source.Tokens → Source.Parsing (List (Endpoint σ))
  | _, ["}"] => do
    if let (name,_) :: _ := blocks then throw s!"missing include {name}"
    return []
  | 0, _ => throw "too many extension methods"
  | n+1, "include" :: name :: rest => do
    Source.fresh {} [] name
    let ([(_,rows)],remaining) := blocks.partition (·.1 == name)
      | throw s!"unknown, ambiguous or repeated include {name}"
    return rows ++ (← additional schema arrays library policy series actions vectors env events remaining n rest)
  | n+1, "external" :: rest => do
    if let some (row,more) ← indexed? arrays env rest then
      return row :: (← additional schema arrays library policy series actions vectors env events blocks n more)
    if let some (row,more) ← LibraryView.parse? library env rest then
      return row :: (← additional schema arrays library policy series actions vectors env events blocks n more)
    if let some (row,more) ← IndexedAction.parse? actions LibraryView.parameter env events rest then
      return row :: (← additional schema arrays library policy series actions vectors env events blocks n more)
    if let some lib := vectors then
      if let some (row,more) ← VectorAction.parse? lib events env rest then
        return row :: (← additional schema arrays library policy series actions vectors env events blocks n more)
    if let some (row,more) ← Series.parse? series schema arrays env rest then
      return row :: (← additional schema arrays library policy series actions vectors env events blocks n more)
    let types := (policy.map ModulePolicy.catalog).getD {}
    let ((m,wide),more) ← Source.externalMethodP types false env [] rest true
    if wide then throw "unsupported bytes32 output"
    let row ← match policy with
      | some config =>
        if m.body.any (fun r => match r.clause with | .emit .. => true | _ => false) &&
           m.body.any (fun r => match r.clause with | .write _ (.assign _) => true | _ => false)
        then Publish.parse config schema events m
        else endpoint schema events m
      | none => endpoint schema events m
    return row :: (← additional schema arrays library policy series actions vectors env events blocks n more)
  | _, _ => throw "expected external method or end of contract"

def resolve (schema : List (Projection σ)) (base : List (Endpoint σ))
    (known : List Fixed.Event) (tokens : List String) (arrays : List (Indexed σ) := [])
    (methodLimit : Nat := 16) (blocks : Blocks σ := [])
    (library : List (LibraryView σ) := [])
    (policy : Option (ModulePolicy σ) := none) (series : List (Series σ) := [])
    (actions : Option (Actions σ) := none)
    (vectors : Option (VectorAction.Library σ) := none) :
    Except String (Extension σ) := do
  let (events,rest) ← if policy.isSome then Wire.declarations (tokens.length+1) tokens else do
    let (decls,rest) ← Source.events 17 tokens
    pure (← decls.mapM eventOf,rest)
  let mut env : Source.Bindings := ("$timestamp",⟨.nat,.scalar "$timestamp",false⟩) :: bindings schema
  for (name,n) in (policy.map ModulePolicy.constants).getD [] do
    Source.fresh {} env name
    unless Atom.uint.accepts n do throw "constant outside uint256"
    env := (name,⟨.nat,.lit n,false⟩) :: env
  for a in arrays do
    Source.fresh {} env a.field
    unless 0 < a.length do throw "expected a nonempty collection"
    env := (a.field,⟨.nat,.scalar a.field,false⟩) :: env
  let reads := (policy.map ModulePolicy.reads).getD []
  let mut views := library
  for (name,f) in reads do
    Source.fresh {} env name
    if (views.any (·.name == name)) || (env.lookup (marker name)).isSome then
      throw s!"ambiguous shared read {name}"
    views := ⟨name,[],[],.uint, fun s msg => show Flow Nat from do return ← f s msg⟩ :: views
  let actions ← actions.mapM fun a => a.resolve schema arrays env reads
  let visible := if policy.isSome then known ++ events else events
  let ms ← Source.runParser (additional schema arrays views policy series actions vectors env visible blocks methodLimit rest)
  let names := (base ++ ms).map (·.header.name)
  unless names.eraseDups.length = names.length do throw "duplicate method"
  let logs := (known ++ events).map (·.name)
  unless logs.eraseDups.length = logs.length do throw "duplicate event"
  return ⟨ms,events⟩

/-- Bind the source bytes to every endpoint body and every event declaration. -/
def Realizes (parsed : Except String (Extension σ)) (base methods : List (Endpoint σ))
    (known events : List Fixed.Event) : Prop :=
  ∃ ext, parsed.toOption = some ext ∧ methods = base ++ ext.methods ∧ events = known ++ ext.events

theorem realizes (parsed : Except String (Extension σ)) (base methods : List (Endpoint σ))
    (known events : List Fixed.Event) (valid : parsed.toOption.isSome = true)
    (rows : methods = base ++ (parsed.toOption.get valid).methods)
    (logs : events = known ++ (parsed.toOption.get valid).events) :
    Realizes parsed base methods known events :=
  ⟨_, (Option.some_get valid).symm, rows, logs⟩

end Projection
end Hence.DSL.Fixed
