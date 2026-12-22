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

/- Scalar actions in an imported module can publish several fields and a log.
    Tests and right hand sides all read the entry state. Only a successful
    checked expression can supply a shared intermediate value. -/
structure ModulePolicy where
  constants : List (String × Nat)
  add : Nat → Nat → Option Nat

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

private abbrev Test (σ : Type) := σ → Context → List Nat → Guard
private abbrev Update (σ : Type) := (σ → Nat → σ) × Read σ

private def reader (schema : List (Projection σ)) (arity : Nat)
    (checked : Option DSL.Expr) (e : DSL.Expr) : Except String (Read σ) := do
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
  | .add .. =>
    unless checked = some e do throw "use a checked let for addition"
    return fun _ _ _ value => value
  | _ => throw "expected a scalar, argument or checked result"

private def test (read : DSL.Expr → Except String (Read σ)) (rule : Rule) :
    Except String (Test σ) := do
  let ⟨[],.require cond none⟩ := rule | throw "expected an unconditional require"
  match cond with
  | .eq a b =>
    let (x,y) := (← read a, ← read b)
    return fun s msg args => ⟨x s msg args 0 = y s msg args 0,inferInstance⟩
  | .le a b =>
    let (x,y) := (← read a, ← read b)
    return fun s msg args => ⟨x s msg args 0 ≤ y s msg args 0,inferInstance⟩
  | .lt a b =>
    let (x,y) := (← read a, ← read b)
    return fun s msg args => ⟨x s msg args 0 < y s msg args 0,inferInstance⟩
  | _ => throw "expected ==, < or <="

private def run (add : Nat → Nat → Option Nat) (tests : List (Test σ)) (sum : Option (Read σ × Read σ))
    (updates : List (Update σ)) (event : Fixed.Event) (values : List (Read σ))
    (s : σ) (msg : Context) (args : List Nat) : Flow (Result σ) :=
  let finish := fun t => (show Flow (Result σ) from pure {
    state := updates.foldl (fun r (put,get) => put r (get s msg args t)) s
    logs := [⟨event, values.map fun get => get s msg args t⟩] })
  -- Every test reads the same input and has exactly the same empty revert.
  -- Keep the conjunction intact until the update planner emits the branches.
  let guard := Guard.all (tests.map fun test => test s msg args)
  do
    @require guard.p guard.inst
    match sum with
    | none => finish 0
    | some (x,y) => do
      let v ← add (x s msg args 0) (y s msg args 0)
      finish v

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

def parse (policy : ModulePolicy) (schema : List (Projection σ)) (events : List Fixed.Event)
    (m : Method) : Except String (Endpoint σ) := do
  unless m.mutability = .nonpayable ∧ m.output = .unit do throw "expected a nonpayable action"
  let ⟨[],.require (.eq .sender (.scalar who)) none⟩ :: _ := m.body
    | throw "expected an authority check"
  unless (← lookupField schema who).output = .address do throw "expected address authority"
  let raw := reader schema m.inputs.length none
  let checks := m.body.takeWhile fun r => match r.clause with
    | .require .. => true
    | _ => false
  let tests ← checks.mapM (test raw)
  let rest := m.body.drop checks.length
  let (checked,sum,rest) ← match rest with
    | ⟨[],.check (.add a b)⟩ :: tail => do
      pure (some (DSL.Expr.add a b),some (← raw a, ← raw b),tail)
    | _ => pure (none,none,rest)
  let read := reader schema m.inputs.length checked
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
    (run policy.add tests sum (changes.map Prod.snd) event (← notice.args.mapM read))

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

/-- A library view has a typed ABI prefix and optional static arguments.
    Configuration specializes the function before any runtime input is decoded.
    The body cannot emit an event or replace the host state. -/
structure LibraryView (σ : Type) where
  name : String
  inputs : List Field
  config : List Field
  output : Atom
  body : Args config (σ → Context → Args inputs (Flow Nat))

namespace LibraryView
private def scalar : Source.Tokens → Except String ((String × Field) × Source.Tokens)
  | x :: ":" :: "Int" :: "@" :: "int128" :: ts => pure ((x,.scalar .int128),ts)
  | x :: ":" :: "UInt" :: "@" :: "uint256" :: ts => pure ((x,.scalar .uint),ts)
  | x :: ":" :: "UInt" :: ts => pure ((x,.scalar .uint),ts)
  | x :: ":" :: "address" :: ts => pure ((x,.scalar .address),ts)
  | x :: ":" :: "bool" :: ts => pure ((x,.scalar .bool),ts)
  | _ => throw "expected a typed scalar parameter"

private def parameter (tokens : Source.Tokens) : Except String ((String × Field) × Source.Tokens) := do
  let ((name,field),rest) ← scalar tokens
  let "[" :: size :: "]" :: tail := rest | return ((name,field),rest)
  let .scalar kind := field | throw "expected a scalar element type"
  let n ← Source.literal size
  unless 0 < n do throw "an ABI array must have positive length"
  -- Still symbolic here. Only a match with the imported signature enables decoding.
  return ((name,.vector kind n),tail)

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
    (library : List (LibraryView σ)) (policy : Option ModulePolicy)
    (series : List (Series σ)) (env : Source.Bindings) (events : List Fixed.Event) (blocks : Blocks σ) :
    Nat → Source.Tokens → Source.Parsing (List (Endpoint σ))
  | _, ["}"] => do
    if let (name,_) :: _ := blocks then throw s!"missing include {name}"
    return []
  | 0, _ => throw "too many extension methods"
  | n+1, "include" :: name :: rest => do
    Source.fresh {} [] name
    let ([(_,rows)],remaining) := blocks.partition (·.1 == name)
      | throw s!"unknown, ambiguous or repeated include {name}"
    return rows ++ (← additional schema arrays library policy series env events remaining n rest)
  | n+1, "external" :: rest => do
    if let some (row,more) ← indexed? arrays env rest then
      return row :: (← additional schema arrays library policy series env events blocks n more)
    if let some (row,more) ← LibraryView.parse? library env rest then
      return row :: (← additional schema arrays library policy series env events blocks n more)
    if let some (row,more) ← Series.parse? series schema arrays env rest then
      return row :: (← additional schema arrays library policy series env events blocks n more)
    let ((m,wide),more) ← Source.externalMethodP {} false env [] rest true
    if wide then throw "unsupported bytes32 output"
    let row ← match policy with
      | some config =>
        if m.body.any (fun r => match r.clause with | .emit .. => true | _ => false) &&
           m.body.any (fun r => match r.clause with | .write _ (.assign _) => true | _ => false)
        then Publish.parse config schema events m
        else endpoint schema events m
      | none => endpoint schema events m
    return row :: (← additional schema arrays library policy series env events blocks n more)
  | _, _ => throw "expected external method or end of contract"

def resolve (schema : List (Projection σ)) (base : List (Endpoint σ))
    (known : List Fixed.Event) (tokens : List String) (arrays : List (Indexed σ) := [])
    (methodLimit : Nat := 16) (blocks : Blocks σ := [])
    (library : List (LibraryView σ) := [])
    (policy : Option ModulePolicy := none) (series : List (Series σ) := []) :
    Except String (Extension σ) := do
  let (decls,rest) ← Source.events 17 tokens
  let events ← decls.mapM eventOf
  let mut env : Source.Bindings := ("$timestamp",⟨.nat,.scalar "$timestamp",false⟩) :: bindings schema
  for (name,n) in (policy.map ModulePolicy.constants).getD [] do
    Source.fresh {} env name
    unless Atom.uint.accepts n do throw "constant outside uint256"
    env := (name,⟨.nat,.lit n,false⟩) :: env
  for a in arrays do
    Source.fresh {} env a.field
    unless 0 < a.length do throw "expected a nonempty collection"
    env := (a.field,⟨.nat,.scalar a.field,false⟩) :: env
  let visible := if policy.isSome then known ++ events else events
  let ms ← Source.runParser (additional schema arrays library policy series env visible blocks methodLimit rest)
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
