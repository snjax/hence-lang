import Hence.DSL.Checked
import Hence.DSL.Fixed.Protocol
import Hence.DSL.Source.Methods

namespace Hence.DSL.Fixed

/-- Scalar surface of an imported model. A getter never grants write access.
    An explicit setter permits guarded writes of the declared type. -/
structure Projection (σ : Type) where
  field : String
  output : Atom
  read : σ → Nat
  write : Option (σ → Nat → σ) := none

namespace Projection
variable {σ : Type}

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

/-- Share the expansion budget across external methods and inclusions. -/
private def additional (schema : List (Projection σ)) (arrays : List (Indexed σ))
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
    return rows ++ (← additional schema arrays env events remaining n rest)
  | n+1, "external" :: rest => do
    if let some (row,more) ← indexed? arrays env rest then
      return row :: (← additional schema arrays env events blocks n more)
    let ((m,wide),more) ← Source.externalMethodP {} false env [] rest true
    if wide then throw "unsupported bytes32 output"
    return (← endpoint schema events m) :: (← additional schema arrays env events blocks n more)
  | _, _ => throw "expected external method or end of contract"

def resolve (schema : List (Projection σ)) (base : List (Endpoint σ))
    (known : List Fixed.Event) (tokens : List String) (arrays : List (Indexed σ) := [])
    (methodLimit : Nat := 16) (blocks : Blocks σ := []) :
    Except String (Extension σ) := do
  let (decls,rest) ← Source.events 17 tokens
  let events ← decls.mapM eventOf
  let mut env : Source.Bindings := ("$timestamp",⟨.nat,.scalar "$timestamp",false⟩) :: bindings schema
  for a in arrays do
    Source.fresh {} env a.field
    unless 0 < a.length do throw "expected a nonempty collection"
    env := (a.field,⟨.nat,.scalar a.field,false⟩) :: env
  let ms ← Source.runParser (additional schema arrays env events blocks methodLimit rest)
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
