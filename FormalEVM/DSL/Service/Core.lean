import FormalEVM.DSL.Source

/- Multi-result methods, payable calls and native transfers. Local obligations
   and state deltas are the same Rule and Expr as ordinary contracts. -/
namespace FormalEVM.DSL.Service

inductive Action where
  | rule (r : Rule) (payment : Option Expr := none)
  | send (recipient amount : Expr) (guards : List Expr := [])
  deriving Repr, DecidableEq

/-- Branches have separate response spaces and must return the same ABI shape. -/
inductive Body where
  | finish (actions : List Action) (result : List Expr)
  | branch (actions : List Action) (test : Expr) (yes no : Body)
  deriving Repr, DecidableEq

structure Entry where
  name : String
  inputs : List Ty
  outputs : List Ty
  payable : Bool
  body : Body
  deriving Repr, DecidableEq

def Entry.canonical (e : Entry) : String :=
  e.name ++ "(" ++ String.intercalate "," (e.inputs.map Ty.abi) ++ ")"

structure Program where
  base : Source.Program
  events : List Event := []
  methods : List Entry := []
  receive : Option Body := none
  deriving Repr, DecidableEq

def Program.declarations (p : Program) : Contract :=
  {p.base.contract with events := p.base.contract.events ++ p.events}

def Program.canonical (p : Program) : List String :=
  p.base.contract.methods.map (·.canonical) ++ p.methods.map Entry.canonical

def Program.method (p : Program) (name : String) : Option Entry :=
  p.methods.find? (·.name == name)

def Action.scope (s : Scope) : Action → Option Scope
  | .rule r payment => do
    -- This layer provides only closed calls. A payable method is a
    -- state-changing method on the underlying zero-value ABI.
    match r.clause with
    | .call i =>
      guard (i.policy == .closed)
      if let some p := payment then
        guard (i.method.mutability == .nonpayable && p.typeOf s == some .uint)
    | .enterTransient => none
    | _ => guard payment.isNone
    r.scope s
  | .send target amount guards => do
    guard (target.typeOf s == some .address && amount.typeOf s == some .uint &&
      guards.all (·.typeOf s == some .bool))
    return s

def Body.valid (outputs : List Ty) (s : Scope) : Body → Bool
  | .finish actions values =>
    match actions.foldlM Action.scope s with
    | none => false
    | some t => values.map (·.typeOf t) == outputs.map some
  | .branch actions test yes no =>
    match actions.foldlM Action.scope s with
    | none => false
    | some t => test.typeOf t == some .bool && yes.valid outputs t && no.valid outputs t

def Entry.valid (c : Contract) (e : Entry) : Bool :=
  let scalar := fun t : Ty => t != .string && t != .unit
  !e.name.isEmpty && e.inputs.all scalar && e.outputs.all scalar &&
    e.body.valid e.outputs {contract := c, inputs := e.inputs}

def Program.valid (p : Program) : Bool :=
  let c := p.declarations
  c.valid && !c.transient &&
    decide ((c.methods.map (·.name) ++ p.methods.map (·.name)).Nodup) &&
    p.methods.all (·.valid c) && (p.receive.all (·.valid [] {contract := c}))

end FormalEVM.DSL.Service
