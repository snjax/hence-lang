import FormalEVM.DSL.Semantics

/- A finite collection of named scalar locations with conservation of their
   total. Storage indices, method selectors and arbitrary code placement do
   not enter the mathematical state or the action descriptions. -/
namespace FormalEVM.DSL.Inventory

inductive Action where
  | read (slot : String)
  | move (src dst : String)
  deriving Repr, DecidableEq

structure Entry where
  name : String
  op : Action
  deriving Repr, DecidableEq

structure Scheme where
  name : String
  slots : List String
  initial : List (String × Nat)
  methods : List Entry
  deriving Repr, DecidableEq

def get (s : State) (slot : String) := s (.scalar slot)

def initialState : List (String × Nat) → State
  | [] => empty
  | (x,v) :: xs => fun k => if k = .scalar x then v else initialState xs k

def init (d : Scheme) : State := initialState d.initial

def balance (xs : List String) (s : State) : Nat := (xs.map (get s)).sum

def Scheme.total (d : Scheme) := balance d.slots (init d)

def sumExpr : List String → Expr
  | [] => .lit 0
  | x :: xs => .add (.scalar x) (sumExpr xs)

def assign (p : String × Nat) : Rule :=
  ⟨[],.write (.scalar p.1) (.assign (.lit p.2))⟩

def shift (src dst : String) : List Rule :=
  [⟨[],.require (.le (.arg 0) (.scalar src)) none⟩,
   ⟨[],.write (.scalar src) (.debit (.arg 0))⟩,
   ⟨[],.write (.scalar dst) (.credit (.arg 0))⟩]

def Entry.method (m : Entry) : Method :=
  match m.op with
  | .read x => {name := m.name, inputs := [], output := .uint, mutability := .view,
                result := .scalar x}
  | .move src dst => {name := m.name, inputs := [.uint], output := .unit,
                      mutability := .nonpayable, body := shift src dst}

def Scheme.contract (d : Scheme) : Contract :=
  {name := d.name, scalars := d.slots, creation := d.initial.map assign,
   methods := d.methods.map Entry.method,
   invariants := [.holds (.eq (sumExpr d.slots) (.lit d.total))]}

def Good (d : Scheme) (s : State) : Prop := balance d.slots s = d.total

def Action.Valid (slots : List String) : Action → Prop
  | .read x => x ∈ slots
  | .move x y => x ∈ slots ∧ y ∈ slots ∧ x ≠ y

instance (xs : List String) (op : Action) : Decidable (op.Valid xs) := by
  cases op <;> unfold Action.Valid <;> infer_instance

structure Scheme.Valid (d : Scheme) : Prop where
  typed : d.contract.valid = true
  distinct : d.slots.Nodup
  initKeys : (d.initial.map Prod.fst).Nodup
  names : (d.methods.map Entry.name).Nodup
  bound : d.total < 2^256
  declared : ∀ p ∈ d.initial, p.1 ∈ d.slots
  supported : ∀ m ∈ d.methods, m.op.Valid d.slots

instance (d : Scheme) : Decidable d.Valid :=
  decidable_of_iff (d.contract.valid = true ∧ d.slots.Nodup ∧ (d.initial.map Prod.fst).Nodup ∧
    (d.methods.map Entry.name).Nodup ∧ d.total < 2^256 ∧
    (∀ p ∈ d.initial, p.1 ∈ d.slots) ∧ (∀ m ∈ d.methods, m.op.Valid d.slots))
    ⟨fun ⟨a,b,c,e,f,g,h⟩ => ⟨a,b,c,e,f,g,h⟩, fun h =>
      ⟨h.typed,h.distinct,h.initKeys,h.names,h.bound,h.declared,h.supported⟩⟩

def put (s : State) (src dst : String) (n : Nat) : State := fun k =>
  if k = .scalar src then get s src - n else
  if k = .scalar dst then get s dst + n else s k

def after (s : State) (src dst : String) (amount : Nat) (static : Bool) : State :=
  if amount ≤ get s src then if static then s else put s src dst amount else s

def readOutcome (v : Nat) : Outcome := {result := .success v}

def moveOutcome (available amount : Nat) (static : Bool) : Outcome :=
  if amount ≤ available then
    if static then {result := .failure .staticViolation} else {result := .success 0}
  else {result := .failure .empty}

end FormalEVM.DSL.Inventory
