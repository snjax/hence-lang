/- Static ABI products. A vector occupies one position in a signature
   and several positions in the wire representation. -/
namespace Hence.DSL.Fixed

inductive Atom where
  | uint | address | bool | int128
  deriving Repr, DecidableEq

def Atom.abi : Atom → String
  | .uint => "uint256"
  | .address => "address"
  | .bool => "bool"
  | .int128 => "int128"

def Atom.accepts : Atom → Nat → Bool
  | .uint, n => decide (n < 2^256)
  | .address, n => decide (n < 2^160)
  | .bool, n => decide (n < 2)
  | .int128, n => decide (n < 2^127 ∨ (2^256 - 2^127 ≤ n ∧ n < 2^256))

def signed (n : Nat) : Int :=
  if n < 2^127 then n else (n : Int) - 2^256

/-- In particular -1 is canonical on the wire but is never coin zero. -/
def index (i : Int) (length : Nat) : Option Nat :=
  if 0 ≤ i ∧ i < (length : Int) then some i.toNat else none

theorem index_iff {i : Int} {n k : Nat} :
    index i n = some k ↔ i = (k : Int) ∧ k < n := by
  unfold index
  split <;> simp <;> omega

theorem signed_index {n : Nat} (canonical : Atom.int128.accepts n)
    {limit : Nat} (small : limit ≤ 2^127) :
    index (signed n) limit = if n < limit then some n else none := by
  simp only [Atom.accepts,decide_eq_true_eq] at canonical
  unfold index signed
  split <;> split <;> split
  all_goals first | rfl | omega | simp <;> omega

theorem canonical_signed {n : Nat} (h : Atom.int128.accepts n) :
    -(2^127 : Int) ≤ signed n ∧ signed n < 2^127 ∧
      (if signed n < 0 then signed n + 2^256 else signed n) = (n : Int) := by
  simp only [Atom.accepts,decide_eq_true_eq] at h
  unfold signed
  split <;> split
  all_goals omega

inductive Field where
  | scalar (kind : Atom)
  | vector (kind : Atom) (length : Nat)
  deriving Repr, DecidableEq

def Field.abi : Field → String
  | .scalar k => k.abi
  | .vector k n => k.abi ++ "[" ++ toString n ++ "]"

def Field.layout : Field → List Atom
  | .scalar k => [k]
  | .vector k n => List.replicate n k

def Field.valid : Field → Bool
  | .scalar _ => true
  | .vector _ n => 0 < n

def accepts : List Atom → List Nat → Bool
  | [], [] => true
  | a :: xs, n :: ns => a.accepts n && accepts xs ns
  | _,_ => false

structure Header where
  name : String
  inputs : List Field
  outputs : List Field
  view : Bool
  deriving Repr, DecidableEq

def signature (name : String) (fields : List Field) :=
  name ++ "(" ++ String.intercalate "," (fields.map Field.abi) ++ ")"

def Header.canonical (h : Header) := signature h.name h.inputs
def Header.layout (h : Header) := h.inputs.flatMap Field.layout
def Header.size (h : Header) := 4 + 32*h.layout.length
def Header.accepts (h : Header) := Fixed.accepts h.layout
def Header.valid (h : Header) : Bool :=
  !h.name.isEmpty && h.inputs.all Field.valid && h.outputs.all Field.valid

structure Event where
  name : String
  inputs : List (Field × Bool)
  deriving Repr, DecidableEq

/-- Keep the complete ABI declaration available to the event checker even
    when a literal declaration is reconstructed from the source. -/
def Event.named (e : Event) : Event := e

def Event.canonical (e : Event) := signature e.name (e.inputs.map Prod.fst)
def Event.valid (e : Event) : Bool :=
  !e.name.isEmpty && (e.inputs.filter Prod.snd).length ≤ 3 &&
    e.inputs.all fun (t,i) => t.valid && (!i || match t with
      | .scalar _ => true
      | .vector .. => false)

structure Interface where
  constructor : List Field
  methods : List Header
  events : List Event
  deriving Repr, DecidableEq

def Interface.valid (a : Interface) : Bool :=
  a.constructor.all Field.valid && a.methods.all Header.valid && a.events.all Event.valid &&
    (a.methods.map Header.canonical).eraseDups.length == a.methods.length &&
    (a.events.map Event.canonical).eraseDups.length == a.events.length

end Hence.DSL.Fixed
