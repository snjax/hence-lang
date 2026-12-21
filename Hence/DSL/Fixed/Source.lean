import Hence.DSL.Source.Factory
import Hence.DSL.Fixed.Balances
import Hence.DSL.Fixed.Trace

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

inductive Guard where
  | funds (reason : ErrorDecl)
  | permission (reason : ErrorDecl)
  deriving Repr, DecidableEq

structure Row where
  name : String
  op : Operation
  acknowledge : Bool := false
  emissions : List Emission := []
  checks : List Guard := []
  early : Nat := 0
  deriving Repr, DecidableEq

structure Model where
  rows : List Row
  events : List Event
  errors : List ErrorDecl
  staticExceptions : List String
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
def knownRead (inputs : List DSL.Ty) : DSL.Rule → Bool
  | ⟨[], .check .sender⟩ => true
  | ⟨[], .check (.arg i)⟩ => i < inputs.length
  | _ => false

open DSL in
/-- The Fixed static check can be moved to entry if the first rule after
    total input reads always attempts an effect. List every other writer. -/
def unconditional : Rule → Bool
  | ⟨[], .write ..⟩ | ⟨[], .emit ..⟩ | ⟨[], .enterTransient⟩ => true
  | _ => false

open DSL in
def firstEffect (rs : List Rule) := rs.head?.any unconditional

open DSL in
def staticExceptions (ms : List Method) := (ms.filter fun m =>
  m.mutability == .nonpayable && !firstEffect (m.body.dropWhile (knownRead m.inputs))).map (·.name)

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

private def guardOf (book table : String) (errors : List ErrorDecl) (op : Operation)
    (test : DSL.Expr) (error : DSL.Notice) : Except String Guard := do
  let (owner, amount) ← match op with
    | .move => pure (DSL.Expr.sender, DSL.Expr.arg 1)
    | .delegated _ => pure (DSL.Expr.arg 0, DSL.Expr.arg 2)
    | _ => throw "only payments support typed debit checks"
  let some reason := errors.find? (·.name == error.name) | throw "undeclared error"
  unless error.inputs == [.address, .uint, .uint] &&
      reason.inputs == [.scalar .address, .scalar .uint, .scalar .uint] do
    throw "expected a debit error with account, available and requested values"
  let funds := DSL.Expr.field book owner
  if test == .le amount funds && error.args == [owner,funds,amount] then return .funds reason
  let permission := DSL.Expr.relation table owner .sender
  if op != .move && test == .le amount permission && error.args == [.sender,permission,amount] then
    return .permission reason
  throw "unsupported debit check or error arguments"

private def row (total book table : String) (events : List Event) (errors : List ErrorDecl)
    (m : DSL.Method) :
    Except String Row := do
  let mut body := []
  let mut emissions := []
  let mut checks := []
  for rule in m.body do
    match rule with
    | ⟨[], .require p (some e)⟩ =>
      unless emissions.isEmpty do throw "debit checks must precede events"
      checks := (p,e) :: checks
    | ⟨[], .emit notice⟩ => emissions := (← emission events m.inputs notice) :: emissions
    | other => unless knownRead m.inputs other do body := other :: body
  if m.mutability == .view && !emissions.isEmpty then throw "unexpected view log"
  let op ← classify total book table m body.reverse
  let guards ← checks.reverse.mapM fun (p,e) => guardOf book table errors op p e
  let early := ((m.body.takeWhile fun r => !unconditional r).filter fun r =>
    match r.clause with | .require .. => true | _ => false).length
  return ⟨m.name, op, m.output == .bool, emissions.reverse, guards, early⟩

def lower (f : DSL.Source.Factory) : Except String Model := do
  let c := f.program.contract
  let ([total], [book], [table]) := (c.scalars, c.fields, c.relations)
    | throw "expected one supply, one account balance and one binary table"
  unless c.invariants == [.sum book (.scalar total)] && !c.transient &&
      c.addresses.isEmpty && c.creation.isEmpty &&
      f.program.bytes32Outputs.isEmpty do
    throw "expected a single sum invariant with no extra state"
  let ctor := f.entry
  let writes := ctor.body.filter fun r => !knownRead ctor.inputs r
  let amount := DSL.Change.assign (.arg 0)
  let issue := DSL.Rule.mk [] (.write (.field book .sender) amount)
  unless ctor.inputs == [.uint] && ctor.output == .unit && ctor.result == .lit 0 &&
      ctor.mutability == .nonpayable && writes.contains issue &&
      writes.erase issue == [⟨[], .write (.scalar total) amount⟩] do
    throw "expected the entire initial supply to be issued to msg.sender"
  let events ← c.events.mapM fun e => do
    let fields ← e.inputs.mapM field
    return Event.mk e.name (fields.zip e.indexed)
  let errors ← c.errors.mapM fun e => do return ErrorDecl.mk e.name (← e.inputs.mapM field)
  return ⟨← c.methods.mapM (row total book table events errors), events, errors,
    staticExceptions c.methods⟩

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

/-- Fold right so the first failing source check determines the revert payload. -/
private def preconditions (r : Row) (s : State) (owner sender amount : Nat)
    (body : Flow (Result State)) : Flow (Result State) :=
  r.checks.foldr (fun check tail => do
    match check with
    | .funds e => requireOr (amount ≤ s.balances owner) e [owner, s.balances owner, amount]
    | .permission e => requireOr (amount ≤ s.limits owner sender) e [sender, s.limits owner sender, amount]
    tail) body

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
  | .move => writer r [.scalar .address, .scalar .uint] fun s msg dst n =>
    preconditions r s msg.sender msg.sender n (do
      let moved ← transferUnits s.balances msg.sender dst n
      pure {state := {s with balances := moved}, logs := logs r msg.sender [dst,n]} : Flow (Result State))
  | .delegated unlimited =>
      writer r [.scalar .address, .scalar .address, .scalar .uint] fun s msg owner dst n =>
      preconditions r s owner msg.sender n (do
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

def wireAtom : Field → Option DSL.Ty
  | .scalar .address => some .address
  | .scalar .uint => some .uint
  | .scalar .bool => some .bool
  | _ => none

private def wire (fields : List Field) := fields.mapM wireAtom

def signatureOf (h : Header) : Option DSL.Signature := do
  let ret ← h.outputs.mapM wireAtom
  guard (ret.length ≤ 1)
  return ⟨h.name, ← h.inputs.mapM wireAtom, ret.headD .unit, if h.view then .view else .nonpayable⟩

/-- Reconstruct the complete DSL interface from the generated endpoints,
independently of operation recognition. Unsupported wire types fail closed. -/
def interfaceOf (methods : List (Endpoint State)) (events : List Event) (errors : List ErrorDecl) :
    Option (List DSL.Ty × DSL.Interface) := do
  let ms ← methods.mapM (signatureOf ∘ Endpoint.header)
  let es ← events.mapM fun e => do
    return DSL.Event.mk e.name (← wire (e.inputs.map Prod.fst)) (e.inputs.map Prod.snd)
  let xs ← errors.mapM fun e => do return DSL.ErrorDef.mk e.name (← wire e.inputs)
  return (← wire init.inputs, ⟨ms,es,xs⟩)

/-- Fixed admits only views in a static frame. The ABI check precedes this
barrier, which in turn precedes any user guard. Ordinary requests and all
views use the parsed rules, including their simultaneous update equations. -/
def execute (m : DSL.Method) (c : DSL.Context) : Option DSL.Plan :=
  if c.static && m.toSignature.accepts c.args && m.mutability == .nonpayable then
    some {result := .failure .staticViolation}
  else m.execute c

/-- Entry behavior for an unlocked local call. ABI rejection and the static
barrier decide failures before either body is entered. On passage this claim
identifies the continuations without asserting body equivalence. -/
def Admission {σ : Type} (m : DSL.Method) (d : Endpoint σ) :=
  ∀ (c : DSL.Context) (s : σ) (msg : Context),
    d.header.accepts c.args = m.toSignature.accepts c.args ∧
    (m.mutability == .nonpayable) = !d.header.view ∧
    if !m.toSignature.accepts c.args then
      execute m c = some {result := .failure .empty} ∧
      d.run s msg c.args false c.static [] = some (.revert none)
    else if c.static && m.mutability == .nonpayable then
      execute m c = some {result := .failure .staticViolation} ∧
      d.run s msg c.args false c.static [] = some .staticViolation
    else execute m c = m.execute c ∧
      d.run s msg c.args false c.static [] = (d.body s msg c.args).replay []

def Admissions {σ : Type} : List DSL.Method → List (Endpoint σ) → Prop
  | [], [] => True
  | m::ms, d::ds => Admission m d ∧ Admissions ms ds
  | _, _ => False

/-- The static barrier preserves the actual interpreter plan outside an
    explicitly checked exception list. The exception is only for well-formed
    static calls. Even for listed methods normal calls retain error order. -/
def EntryAgreement (ms : List DSL.Method) (excluded : List String) : Prop :=
  excluded = staticExceptions ms ∧
  ∀ m ∈ ms, ∀ c : DSL.Context,
    (c.static = false ∨ m.toSignature.accepts c.args = false ∨ m.name ∉ excluded) →
    execute m c = m.execute c

/-- Project the account book to the declared names. Undeclared keys remain zero. -/
def readAt (c : DSL.Contract) (s : State) : DSL.State
  | .scalar n => if c.scalars.contains n then s.supply else 0
  | .field n x => if c.fields.contains n then s.balances x else 0
  | .relation n x y => if c.relations.contains n then s.limits x y else 0

def viewAnswer (s : State) : Option DSL.Plan → Option (Answer (Result State))
  | some ⟨⟨.success n, []⟩, []⟩ => some (.success ⟨s,[n],[]⟩)
  | some ⟨⟨.failure .empty, []⟩, []⟩ => some (.revert none)
  | _ => none

/-- Every unlocked getter returns exactly the source word without any traces
    or writes, or both executions revert with empty data. -/
def ViewAgreement (spec : DSL.Contract) (m : DSL.Method) (d : Endpoint State) :=
  ∀ (s : State) (msg : Context) (args : List Nat) (ro : Bool),
    let c : DSL.Context := {read := readAt spec s, sender := msg.sender, args, static := ro}
    ∃ a, viewAnswer s (m.execute c) = some a ∧ d.run s msg args false ro [] = some a

def Views (spec : DSL.Contract) (ds : List (Endpoint State)) :=
  spec.methods.length = ds.length ∧
  ∀ p ∈ spec.methods.zip ds, p.1.mutability = .view → ViewAgreement spec p.1 p.2

/-- At most one post-state satisfies the relational plan. Unlike realization,
    this requirement is specific to deterministic account books. -/
def OnlySolution (p : DSL.Plan) (c : DSL.Contract) (s : DSL.State) : Prop :=
  ∀ a b, p.realizes c s a → p.realizes c s b → a = b

/-- Every ABI-admissible issue initializes the complete source state. -/
def Initiates (f : DSL.Source.Factory) :=
  ∀ (msg : Context) (n : Nat), msg.sender < 2^160 → n < 2^256 →
    ∃ s, init.init msg [n] = .done s ∧
      f.initializes msg.sender [n] [] ⟨.success 0,[]⟩ (readAt f.program.contract s) ∧
      ∀ p, f.entry.execute {sender := msg.sender, args := [n]} [] = some p →
        OnlySolution p f.program.contract DSL.empty

/-- Failed calls have no committed effects. The declared ABI fixes the types
    and order of the named events and custom errors. -/
def observed (ty : DSL.Ty) (out : DSL.Outcome) (a : Answer (Result State)) : Prop :=
  match out.result, a with
  | .success n, .success r =>
    r.values = (if ty == DSL.Ty.unit then [] else [n]) ∧
    r.logs.map (fun (l : Log) => (l.event.name,l.values)) = out.logs
  | .failure .empty, .revert none => True
  | .failure (.typed name args), .revert (some (.custom decl xs _)) => name = decl.name ∧ args = xs
  | .failure .staticViolation, .staticViolation => True
  | _,_ => False

/-- Proposed location of the first static-forbidden effect. This is a hint.
    Both the parsed method and the bytecode must independently agree. -/
def Row.barrier (r : Row) (s : State) (msg : Context) (args : List Nat) : Bool :=
  let owner := if r.op == .move then msg.sender else args[0]?.getD 0
  let n := args.getLast?.getD 0
  (r.checks.take r.early).all fun
    | .funds _ => decide (n ≤ s.balances owner)
    | .permission _ => decide (n ≤ s.limits owner msg.sender)

def barrier (model : Model) (d : Endpoint State) (s : State) (msg : Context) (args : List Nat) : Bool :=
  match model.rows.find? (·.name == d.header.name) with
  | some r => r.barrier s msg args
  | none => true

def StaticWriter (model : Model) (c : DSL.Contract) (m : DSL.Method) (d : Endpoint State) :=
  ∀ (s : State) (msg : Context) (args : List Nat),
   sumsTo s.balances s.supply → s.supply < 2^256 → (∀ x y, s.limits x y < 2^256) →
   msg.sender < 2^160 → m.toSignature.accepts args = true →
    ∃ p, m.execute {read := readAt c s, sender := msg.sender, args, static := true} = some p ∧
      if barrier model d s msg args then p.toOutcome = ⟨.failure .staticViolation,[]⟩
      else ∃ err msg', (d.body s msg args).replay [] = some (.revert (some err)) ∧
        p.toOutcome.result = .failure msg' ∧ observed m.output p.toOutcome (.revert (some err))

def Statics (model : Model) (c : DSL.Contract) : List DSL.Method → List (Endpoint State) → Prop
  | [], [] => True
  | m::ms, d::ds => (m.mutability = .view ∨ StaticWriter model c m d) ∧ Statics model c ms ds
  | _, _ => False

def after (s : State) : Answer (Result State) → State
  | .success r => r.state
  | _ => s

/-- Compare both interpreters on every admitted non-static request. The
    supply, book and limits are precisely the preconditions of a loaded
    account book. Admission handles dirty calldata and the static barrier. -/
def Writer (c : DSL.Contract) (m : DSL.Method) (d : Endpoint State) :=
  ∀ (s : State) (msg : Context) (args : List Nat),
   sumsTo s.balances s.supply → s.supply < 2^256 → (∀ x y, s.limits x y < 2^256) →
   msg.sender < 2^160 → m.toSignature.accepts args = true →
    ∃ p a, m.execute {read := readAt c s, sender := msg.sender, args} = some p ∧
      (d.body s msg args).replay [] = some a ∧ observed m.output p.toOutcome a ∧
      OnlySolution p c (readAt c s) ∧
      p.realizes c (readAt c s) (readAt c (after s a))

def Writers (c : DSL.Contract) : List DSL.Method → List (Endpoint State) → Prop
  | [], [] => True
  | m::ms, d::ds => (m.mutability = .view ∨ Writer c m d) ∧ Writers c ms ds
  | _, _ => False

/-- Check both the closed denotation and the original ABI in the kernel.
Successful parsing in the first conjunct rules out two failed decodings. -/
def Bound (raw : List Nat) (model : Model) (methods : List (Endpoint State)) (events : List Event)
    (errors : List ErrorDecl) :=
  ((parse raw).toOption = some model ∧
   (DSL.Source.Factory.parse raw).toOption.map (fun f => (f.entry.inputs, f.program.contract.abi)) =
      interfaceOf methods events errors ∧
   (DSL.Source.Factory.parse raw).toOption.map (fun f => staticExceptions f.program.contract.methods) =
      some model.staticExceptions) ∧
  methods = model.rows.map Row.endpoint ∧ events = model.events ∧ errors = model.errors ∧
  ∀ f, (DSL.Source.Factory.parse raw).toOption = some f →
    Admissions f.program.contract.methods methods ∧
    EntryAgreement f.program.contract.methods model.staticExceptions ∧ Views f.program.contract methods ∧
    Initiates f ∧ Writers f.program.contract f.program.contract.methods methods

end HenceSourceBook
