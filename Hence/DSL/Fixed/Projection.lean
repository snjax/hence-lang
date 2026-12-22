import Hence.DSL.Checked
import Hence.DSL.Fixed.Protocol
import Hence.DSL.Source.Methods

namespace Hence.DSL.Fixed

/-- Scalar surface of an imported model. A getter never grants write access.
    Only explicitly exported pending values support resets and delayed increases. -/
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
    let [⟨[],.require (.eq .sender (.scalar who)) none⟩,
         ⟨[],.write (.scalar target) (.assign (.lit 0))⟩] := m.body
      | throw s!"expected an authority check and a single reset in {m.name}"
    let auth ← lookupField schema who
    let dest ← lookupField schema target
    let some put := dest.write | throw s!"cannot reset {target}"
    unless auth.output = .address ∧ dest.output = .uint do throw "invalid field types"
    return action m.name [] fun s msg => show Flow (Result σ) from do
      require (msg.sender = auth.read s)
      return {state := put s 0}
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

/-- Only external methods extend this model. Keep the expansion budget
    shared between them and reject any unused declarations. -/
private def additional (env : Source.Bindings) : Nat → Source.Tokens → Source.Parsing (List Method)
  | _, ["}"] => return []
  | 0, _ => throw "too many extension methods"
  | n+1, "external" :: rest => do
    let ((m,wide),more) ← Source.externalMethodP {} false env [] rest true
    if wide then throw "unsupported bytes32 output"
    return m :: (← additional env n more)
  | _, _ => throw "expected external method or end of contract"

def resolve (schema : List (Projection σ)) (base : List (Endpoint σ))
    (known : List Fixed.Event) (tokens : List String) : Except String (Extension σ) := do
  let (decls,rest) ← Source.events 17 tokens
  let events ← decls.mapM eventOf
  let ms ← Source.runParser (additional (bindings schema) 16 rest)
  let names := (base.map (·.header.name)) ++ ms.map (·.name)
  unless names.eraseDups.length = names.length do throw "duplicate method"
  let logs := (known ++ events).map (·.name)
  unless logs.eraseDups.length = logs.length do throw "duplicate event"
  return ⟨← ms.mapM (endpoint schema events),events⟩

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
