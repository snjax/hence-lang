import Hence.DSL.Boundary

/- Protocol terms. No parser, layout, bytecode, or automated prover is imported here. -/
namespace Hence.DSL

inductive Ty where
  | uint | address | bool | unit | uint8 | string
  /-- Adjacent words of one static ABI tuple. They keep their individual
      offsets in the execution context. Only a complete pair is valid. -/
  | uintHi | uintLo
  deriving Repr, DecidableEq

def Ty.abi : Ty → String
  | .uint | .uintHi | .uintLo => "uint256"
  | .address => "address"
  | .bool => "bool"
  | .unit => ""
  | .uint8 => "uint8"
  | .string => "string"

def Ty.fits : Ty → Nat → Bool
  | .uint, n | .uintHi, n | .uintLo, n => decide (n < 2^256)
  | .address, n => decide (n < 2^160)
  | .bool, n => decide (n < 2)
  | .unit, n => n == 0
  | .uint8, n => decide (n < 256)
  | .string, _ => false   -- dynamic data is never a single ABI word

inductive Mutability where
  | pure | view | nonpayable
  deriving Repr, DecidableEq

inductive Key where
  | scalar (name : String)
  | field (name : String) (owner : Nat)
  | relation (name : String) (left right : Nat)
  deriving Repr, DecidableEq

abbrev State := Key → Nat

def empty : State := fun _ => 0

structure Context where
  args : List Nat := []
  sender : Nat := 0
  read : State := empty
  static : Bool := false
  responses : List Nat := []

inductive Expr where
  | arg (index : Nat)
  | lit (n : Nat)
  | byte (n : Nat)
  | text (s : String)
  | addr (n : Nat)
  | boolean (b : Bool)
  | sender
  | scalar (name : String)
  | field (name : String) (owner : Expr)
  | relation (name : String) (left right : Expr)
  | add (x y : Expr)
  | sub (x y : Expr)
  | mul (x y : Expr)
  | div (x y : Expr)
  | eq (x y : Expr)
  | lt (x y : Expr)
  | le (x y : Expr)
  | ne (x y : Expr)
  | response (index : Nat)
  | boundary (slot : Nat) (upper predicate : Expr)
  deriving Repr, DecidableEq

/-- Arithmetic is unbounded. A partial operation has no value outside its domain. -/
def Expr.eval : Expr → Context → Option Nat
  | .arg i, c => c.args[i]?
  | .lit n, _ | .addr n, _ | .byte n, _ => some n
  | .text _, _ => none
  | .boolean b, _ => some (if b then 1 else 0)
  | .sender, c => some c.sender
  | .scalar n, c => some (c.read (.scalar n))
  | .field n a, c => do return c.read (.field n (← a.eval c))
  | .relation n a b, c => do return c.read (.relation n (← a.eval c) (← b.eval c))
  | .add x y, c => do return (← x.eval c) + (← y.eval c)
  | .sub x y, c => do
    let a ← x.eval c
    let b ← y.eval c
    if b ≤ a then some (a - b) else none
  | .mul x y, c => do return (← x.eval c) * (← y.eval c)
  | .div x y, c => do
    let a ← x.eval c
    let b ← y.eval c
    if b = 0 then none else some (a / b)
  | .eq x y, c => do return if (← x.eval c) = (← y.eval c) then 1 else 0
  | .lt x y, c => do return if (← x.eval c) < (← y.eval c) then 1 else 0
  | .le x y, c => do return if (← x.eval c) ≤ (← y.eval c) then 1 else 0
  | .ne x y, c => do return if (← x.eval c) ≠ (← y.eval c) then 1 else 0
  | .response i, c => c.responses[i]?
  | .boundary slot upper predicate, c => do
    let hi ← upper.eval c
    -- A nested occurrence keeps its lexical arguments when a let binding
    -- expands under a different boundary, even if the two binders share a slot.
    Boundary.run (fun n => predicate.eval {c with args := c.args.take slot ++ [n]}) hi

def Expr.key : Expr → Context → Option Key
  | .scalar n, _ => some (.scalar n)
  | .field n a, c => do return .field n (← a.eval c)
  | .relation n a b, c => do return .relation n (← a.eval c) (← b.eval c)
  | _, _ => none

/-- In the mathematical result a string is the natural number encoding a byte 1
    followed by its UTF-8 bytes. The sentinel preserves leading zero bytes.
    This representation is independent of Solidity's offset/length encoding. -/
def packUTF8 (s : String) : Nat :=
  s.toUTF8.data.toList.foldl (fun n b => 256 * n + b.toNat) 1

/-- Check the declared wire type only at the return boundary. -/
def Expr.output (e : Expr) (ty : Ty) (c : Context) : Option Nat := do
  if ty == .string then
    match e with
    | .text s => return packUTF8 s
    | _ => none
  else
    let n ← e.eval c
    if ty.fits n then some n else none

inductive Dependency where
  | abi | assumed (name : String) | certified (name : String)
  deriving Repr, DecidableEq

inductive Policy where
  | closed
  | callback (allowed : List String) (phase : String)
  deriving Repr, DecidableEq

structure Signature where
  name : String
  inputs : List Ty
  output : Ty
  mutability : Mutability
  deriving Repr, DecidableEq

def Ty.word : Ty → Ty
  | .uintHi | .uintLo => .uint
  | t => t

def Ty.validInputs : List Ty → Bool
  | [] => true
  | .uintHi :: .uintLo :: rest => validInputs rest
  | t :: rest => t.word == t && t != .unit && t != .string && validInputs rest

def Ty.parameters : List Ty → List String
  | [] => []
  | .uintHi :: .uintLo :: rest => "(uint256,uint256)" :: parameters rest
  | t :: rest => t.abi :: parameters rest

def Signature.canonical (sig : Signature) : String :=
  sig.name ++ "(" ++ String.intercalate "," (Ty.parameters sig.inputs) ++ ")"

structure Interaction where
  target : Expr
  method : Signature
  args : List Expr
  dependency : Dependency
  policy : Policy := .closed
  deriving Repr, DecidableEq

structure Notice where
  name : String
  inputs : List Ty
  args : List Expr
  deriving Repr, DecidableEq

inductive Change where
  | assign (value : Expr)
  | unknown
  /-- A predicate on the final value of this unknown. Argument zero
      denotes the result and the remaining arguments are entry snapshots. -/
  | constrain (captures : List Expr) (predicate : Expr)
  | credit (value : Expr)
  | debit (value : Expr)
  deriving Repr, DecidableEq

inductive Clause where
  | enterTransient
  | require (condition : Expr) (reason : Option Notice)
  | write (target : Expr) (effect : Change)
  | emit (event : Notice)
  | call (interaction : Interaction)
  | check (expression : Expr)
  deriving Repr, DecidableEq

structure Rule where
  guards : List Expr := []
  clause : Clause
  deriving Repr, DecidableEq

/-- A transient guard is acquired once, immediately before the first
    state-changing external interaction. Prior guards retain their errors. -/
def guardCalls : List Rule → List Rule
  | [] => []
  | r :: rs =>
    match r.clause with
    | .call i => if i.method.mutability == .nonpayable then ⟨[],.enterTransient⟩ :: r :: rs
                 else r :: guardCalls rs
    | _ => r :: guardCalls rs

structure Method extends Signature where
  body : List Rule := []
  result : Expr := .lit 0
  deriving Repr, DecidableEq

def Method.outputValue (m : Method) (c : Context) : Option Nat :=
  m.result.output m.output c

inductive Invariant where
  | sum (field : String) (total : Expr)
  | every (predicate : Expr)
  | holds (predicate : Expr)
  deriving Repr, DecidableEq

structure Event where
  name : String
  inputs : List Ty
  indexed : List Bool
  deriving Repr, DecidableEq

structure ErrorDef where
  name : String
  inputs : List Ty
  deriving Repr, DecidableEq

structure Interface where
  functions : List Signature
  events : List Event := []
  errors : List ErrorDef := []
  deriving Repr, DecidableEq

structure Contract where
  name : String
  scalars : List String := []
  addresses : List String := []
  fields : List String := []
  relations : List String := []
  invariants : List Invariant := []
  creation : List Rule := []
  methods : List Method
  events : List Event := []
  errors : List ErrorDef := []
  transient : Bool := false
  deriving Repr, DecidableEq

def Contract.abi (c : Contract) : Interface :=
  ⟨c.methods.map (·.toSignature), c.events, c.errors⟩

def Contract.method (c : Contract) (name : String) : Option Method :=
  c.methods.find? fun m => m.name == name

end Hence.DSL
