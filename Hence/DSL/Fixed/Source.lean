import Hence.DSL.Source.Factory
import Hence.DSL.Fixed.Balances

/- Closed source profile for a conserved account book with a binary table.
The only input is a byte list. No contract identifier becomes Lean syntax. -/
open Hence DSL.Fixed

namespace HenceSourceBook

structure State where
  supply : Nat
  balances : Nat → Nat
  limits : Nat → Nat → Nat

def «invariant» (s : State) : Prop := sumsTo s.balances s.supply

def init : Constructor State := boot [.scalar .uint] fun msg initial =>
  (pure ⟨initial, singleBalance msg.sender initial, fun _ _ => 0⟩ : Flow State)

inductive Operand where
  | sender
  | arg (index : Nat)
  deriving Repr, DecidableEq

structure Emission where
  declaration : Event
  args : List Operand
  deriving Repr, DecidableEq

inductive Operation where
  | total
  | balance
  | permission
  | grant
  | move
  | delegated (unlimited : Bool)
  deriving Repr, DecidableEq

structure Row where
  name : String
  op : Operation
  acknowledge : Bool := false
  emissions : List Emission := []
  deriving Repr, DecidableEq

structure Model where
  rows : List Row
  events : List Event
  deriving Repr, DecidableEq

private def field : DSL.Ty → Except String Field
  | .address => pure (.scalar .address)
  | .uint => pure (.scalar .uint)
  | _ => throw "book event fields must be address or UInt"

private def emission (events : List Event) (inputs : List DSL.Ty) (n : DSL.Notice) :
    Except String Emission := do
  let fields ← n.inputs.mapM field
  let some decl := events.find? (fun e => e.name == n.name && e.inputs.map Prod.fst == fields)
    | throw s!"undeclared event {n.name}"
  unless n.args.length == n.inputs.length do throw "incorrect event arity"
  let args ← (n.args.zip n.inputs).mapM fun (value, ty) => do
    match value with
    | .sender => if ty == .address then pure Operand.sender else throw "incorrect sender type"
    | .arg i => if inputs[i]? == some ty then pure (Operand.arg i) else throw "incorrect argument type"
    | _ => throw "event values must be sender or arguments"
  return ⟨decl, args⟩

/-- Bindings and transition arguments get explicit evaluation checks in the parser.
Erase only reads known to be defined at every ABI-admitted entry. -/
private def trivial (inputs : List DSL.Ty) : DSL.Rule → Bool
  | ⟨[], .check .sender⟩ => true
  | ⟨[], .check (.arg i)⟩ => i < inputs.length
  | _ => false

private def payment (book : String) (src dst n : DSL.Expr) (writes : List DSL.Rule) : Bool :=
  let debit := DSL.Rule.mk [] (.write (.field book src) (.debit n))
  let recipient := DSL.Expr.field book dst
  -- With a conserved sum and no other balance writes the recipient is determined.
  -- The explicit debit still checks solvency on a self-transfer.
  writes.contains debit &&
    let rest := writes.erase debit
    rest == [⟨[], .write recipient .unknown⟩] || rest == [⟨[], .write recipient (.credit n)⟩]

private def classify (total book table : String) (m : DSL.Method) (body : List DSL.Rule) :
    Except String Operation := do
  let a := DSL.Expr.arg 0
  let b := DSL.Expr.arg 1
  let n := DSL.Expr.arg 2
  if m.mutability == .view && m.output == .uint && body.isEmpty then
    if m.inputs.isEmpty && m.result == .scalar total then return .total
    if m.inputs == [.address] && m.result == .field book a then return .balance
    if m.inputs == [.address,.address] && m.result == .relation table a b then return .permission
  if m.mutability == .nonpayable &&
      ((m.output == .bool && m.result == .boolean true) ||
       (m.output == .unit && m.result == .lit 0)) then
    if m.inputs == [.address,.uint] then
      if body == [⟨[], .write (.relation table .sender a) (.assign b)⟩] then return .grant
      if payment book .sender a b body then return .move
    if m.inputs == [.address,.address,.uint] then
      let key := DSL.Expr.relation table a .sender
      let some charge := body.find? (·.clause == .write key (.debit n))
        | throw s!"{m.name} requires a debit from the owner's permission for msg.sender"
      if payment book a b n (body.erase charge) then
        if charge.guards.isEmpty then return .delegated false
        if charge.guards == [.ne key (.sub (.lit (2^256)) (.lit 1))] ||
            charge.guards == [.ne key (.lit (2^256 - 1))] then return .delegated true
  throw s!"{m.name} is outside the conserved account book profile"

private def row (total book table : String) (events : List Event) (m : DSL.Method) :
    Except String Row := do
  let mut body := []
  let mut emissions := []
  for rule in m.body do
    match rule with
    | ⟨[], .emit notice⟩ => emissions := (← emission events m.inputs notice) :: emissions
    | other => unless trivial m.inputs other do body := other :: body
  if m.mutability == .view && !emissions.isEmpty then throw "unexpected view log"
  let op ← classify total book table m body.reverse
  return ⟨m.name, op, m.output == .bool, emissions.reverse⟩

def lower (f : DSL.Source.Factory) : Except String Model := do
  let c := f.program.contract
  let ([total], [book], [table]) := (c.scalars, c.fields, c.relations)
    | throw "expected one supply, one account balance and one binary table"
  unless c.invariants == [.sum book (.scalar total)] && !c.transient &&
      c.errors.isEmpty && c.addresses.isEmpty && c.creation.isEmpty &&
      f.program.bytes32Outputs.isEmpty do
    throw "expected a single sum invariant with no extra state or errors"
  let ctor := f.entry
  let writes := ctor.body.filter fun r => !trivial ctor.inputs r
  let amount := DSL.Change.assign (.arg 0)
  let issue := DSL.Rule.mk [] (.write (.field book .sender) amount)
  unless ctor.inputs == [.uint] && ctor.output == .unit && ctor.result == .lit 0 &&
      ctor.mutability == .nonpayable && writes.contains issue &&
      writes.erase issue == [⟨[], .write (.scalar total) amount⟩] do
    throw "expected the entire initial supply to be issued to msg.sender"
  let events ← c.events.mapM fun e => do
    let fields ← e.inputs.mapM field
    return Event.mk e.name (fields.zip e.indexed)
  return ⟨← c.methods.mapM (row total book table events), events⟩

def parse (raw : List Nat) : Except String Model := DSL.Source.Factory.parse raw >>= lower

private def logs (r : Row) (sender : Nat) (args : List Nat) : List Log :=
  r.emissions.map fun e => ⟨e.declaration, e.args.map fun
    | .sender => sender
    | .arg i => args[i]?.getD 0⟩

private def writer (r : Row) (inputs : List Field)
    (f : State → Context → Args inputs (Flow (Result State))) : Endpoint State :=
  match r.acknowledge with
  | true => ackAction r.name inputs f
  | false => action r.name inputs f

def Row.endpoint (r : Row) : Endpoint State :=
  match r.op with
  | .total => query r.name [] .uint fun s _ => (pure s.supply : Flow Nat)
  | .balance => query r.name [.scalar .address] .uint fun s _ a => (pure (s.balances a) : Flow Nat)
  | .permission => query r.name [.scalar .address, .scalar .address] .uint
      fun s _ a b => (pure (s.limits a b) : Flow Nat)
  | .grant => writer r [.scalar .address, .scalar .uint] fun s msg spender n =>
      (pure {
        state := {s with limits := fun a b =>
          if a = msg.sender ∧ b = spender then n else s.limits a b}
        logs := logs r msg.sender [spender,n]
      } : Flow (Result State))
  | .move => writer r [.scalar .address, .scalar .uint] fun s msg dst n => (do
      let moved ← transferUnits s.balances msg.sender dst n
      pure {state := {s with balances := moved}, logs := logs r msg.sender [dst,n]} : Flow (Result State))
  | .delegated unlimited =>
      writer r [.scalar .address, .scalar .address, .scalar .uint] fun s msg owner dst n => (do
        let moved ← transferUnits s.balances owner dst n
        let remaining ← DSL.Checked.sub (s.limits owner msg.sender)
          (match unlimited with
          | true => finiteDebit (s.limits owner msg.sender) n
          | false => n)
        pure {
          state := {s with balances := moved, limits := fun a b =>
            if a = owner ∧ b = msg.sender then remaining else s.limits a b}
          logs := logs r msg.sender [owner,dst,n]
        } : Flow (Result State))

/-- The parser and the closed denotation are both pinned by the delivery theorem.
The elaborator merely proposes a normal form convenient for automatic replay. -/
def Bound (raw : List Nat) (model : Model) (methods : List (Endpoint State)) (events : List Event) :=
  (parse raw).toOption = some model ∧ methods = model.rows.map Row.endpoint ∧ events = model.events

end HenceSourceBook
