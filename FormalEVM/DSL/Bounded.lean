import FormalEVM.DSL.Semantics

/- A bounded ABI string is an opaque sequence of bytes. Encoding preserves
   exact length, zero bytes and even invalid UTF-8. The ordinary Nat model
   can store it in a length and enough right-padded words for its capacity.
   These keys describe the model, not a required EVM storage layout. -/
namespace FormalEVM.DSL.Bounded

abbrev Bytes := List UInt8

def number : Nat → Bytes → Nat
  | 0,_ => 0
  | n+1,bs => (bs.headD 0).toNat * 256^n + number n bs.tail

structure Field where
  name : String
  capacity : Nat
  deriving DecidableEq, Repr

def Field.keys (f : Field) : List String :=
  f.name :: (if f.capacity ≤ 32 then [f.name ++ "$0"] else [f.name ++ "$0", f.name ++ "$1"])

def Field.words (f : Field) (bs : Bytes) : List Nat :=
  bs.length :: number 32 bs :: (if f.capacity ≤ 32 then [] else [number 32 (bs.drop 32)])

def Field.holds (f : Field) (s : State) (bs : Bytes) : Prop :=
  bs.length ≤ f.capacity ∧ f.keys.map (fun k => s (.scalar k)) = f.words bs

def Field.assign (f : Field) (start : Nat) : List Rule :=
  f.keys.zipWith (fun key i => ⟨[],.write (.scalar key) (.assign (.arg (start+i)))⟩)
    (List.range f.keys.length)

inductive Input where
  | scalar
  | text (capacity : Nat)
  deriving DecidableEq, Repr

def Input.wire : Input → Ty
  | .scalar => .uint
  | .text _ => .string

def Input.width : Input → Nat
  | .scalar => 1
  | .text n => if n ≤ 32 then 2 else 3

inductive Value where
  | scalar (n : Nat)
  | text (bs : Bytes)
  deriving DecidableEq, Repr

def Input.lower : Input → Value → Option (List Nat)
  | .scalar, .scalar n => if n < 2^256 then some [n] else none
  | .text n, .text bs =>
    if bs.length ≤ n then some ((Field.mk "" n).words bs) else none
  | _,_ => none

def lower : List Input → List Value → Option (List Nat)
  | [],[] => some []
  | a::as,b::bs => do return (← a.lower b) ++ (← lower as bs)
  | _,_ => none

/-- An argument-dependent decimal scale lives at the constructor boundary.
    The scale itself must fit a word, even for zero initial issuance. -/
structure Action where
  method : Method
  params : List Input
  exponent : Option Nat := none
  deriving DecidableEq, Repr

def Action.args (a : Action) (vs : List Value) : Option (List Nat) := do
  let xs ← lower a.params vs
  let some pos := a.exponent | return xs
  let e ← xs[pos]?
  guard (e ≤ 77)
  return xs ++ [10^e]

def Action.abi (a : Action) : Signature :=
  {a.method.toSignature with inputs := a.params.map Input.wire}

structure Program where
  base : Contract
  fields : List Field
  constructor : Action
  readers : List (String × Field)
  writers : List Action
  deriving Repr, DecidableEq

def Program.runtime (p : Program) : Contract :=
  {p.base with methods := p.base.methods ++ p.writers.map Action.method}

def Program.creation (p : Program) : Contract :=
  {p.base with methods := [p.constructor.method]}

def Program.abi (p : Program) : Interface :=
  let getters : List Signature := p.readers.map fun r => ⟨r.1,[],.string,.view⟩
  {p.base.abi with functions := p.base.abi.functions ++ getters ++ p.writers.map Action.abi}

def Program.initializes (p : Program) (caller : Nat) (args : List Value)
    (out : Outcome) (next : State) : Prop :=
  match p.constructor.args args with
  | none => out = {result := .failure .empty} ∧ next = empty
  | some actual =>
    p.creation.admits "constructor" {sender := caller,args := actual} [] out next

def Program.write (p : Program) (name : String) (args : List Value) (ctx : Context)
    (replies : List Reply) (out : Outcome) (next : State) : Prop :=
  match (p.writers.find? (·.method.name == name)).bind (·.args args) with
  | none => replies = [] ∧ out = {result := .failure .empty} ∧ next = ctx.read
  | some actual => p.runtime.admits name {ctx with args := actual} replies out next

def Program.read (p : Program) (name : String) (s : State) (bs : Bytes) (next : State) : Prop :=
  ∃ f, p.readers.lookup name = some f ∧ f.holds s bs ∧ next = s

end FormalEVM.DSL.Bounded
