/-!
The specification language of Hence after parsing. A contract is a set of
tables of natural numbers, their invariants and the transitions that change
them. Nothing here mentions storage slots, machine words or loops.

Local names are numbered. The arguments of a method come first, every later
binding takes the next number. Finite enumerations are already expanded.
-/
namespace Hence.Core.Spec

/-- Every value is a natural number. A type is an initial segment of them. -/
inductive Ty where
  /-- Any natural number. -/
  | uint
  /-- A number below `2^bits`. The protocol itself declares this limit. -/
  | word (bits : Nat)
  | address
  | bool
  /-- A member of a finite enumeration. -/
  | index (size : Nat)
  | bytes32
  /-- A string of at most `max` bytes, numbered by `pack`. -/
  | text (max : Nat)
  deriving Repr, DecidableEq

/-- Byte strings and natural numbers correspond one to one. The empty string is zero. -/
def pack (bytes : List Nat) : Nat := bytes.foldl (fun n b => 256 * n + b + 1) 0

/-- The number of byte strings of length at most `max`. -/
def packed (max : Nat) : Nat := (List.range (max+1)).foldl (fun n k => n + 256^k) 0

def Ty.bound : Ty → Option Nat
  | .uint => none
  | .word bits => some (2^bits)
  | .address => some (2^160)
  | .bool => some 2
  | .index size => some size
  | .bytes32 => some (2^256)
  | .text max => some (packed max)

def Ty.has (t : Ty) (n : Nat) : Bool := t.bound.all (n < ·)

/-- Every value of this type is below `n`. -/
def Ty.under (t : Ty) (n : Nat) : Bool := t.bound.any (· ≤ n)

/-- How one value travels in calldata, return data, logs and errors. -/
inductive Wire where
  | uint (bits : Nat)
  /-- A signed word. A negative word carries no natural number and is rejected. -/
  | int (bits : Nat)
  | address
  | bool
  | bytes32
  /-- A number as `count` bytes, the most significant first. They stand at the left end of their word, see `Abi.Wire.word`. -/
  | bytes (count : Nat)
  /-- Two words, the most significant first, in the ABI type `(uint256,uint256)`. -/
  | pair
  | string
  /-- A return value of a peer. Empty return data counts as `true`. -/
  | ack
  deriving Repr, DecidableEq

def Wire.abi : Wire → String
  | .uint bits => s!"uint{bits}"
  | .int bits => s!"int{bits}"
  | .address => "address"
  | .bool | .ack => "bool"
  | .bytes32 => "bytes32"
  | .bytes count => s!"bytes{count}"
  | .pair => "(uint256,uint256)"
  | .string => "string"

/-- Numbers the wire can carry. A larger result cannot be returned. -/
def Wire.carries : Wire → Nat → Bool
  | .uint bits, n => n < 2^bits
  | .int bits, n => n < 2^(bits-1)
  | .address, n => n < 2^160
  | .bool, n | .ack, n => n < 2
  | .bytes32, n => n < 2^256
  | .bytes count, n => n < 2^(8*count)
  | .pair, n => n < 2^512
  | .string, _ => true

/-- What old code makes of a word that does not fit this wire. It keeps the low bits, and a bool is true for every word but 0.
    A signed word keeps its low bits as well, and if they are negative it still carries no natural number. -/
def Wire.cut : Wire → Nat → Nat
  | .uint bits, n | .int bits, n => n % 2^bits
  | .address, n => n % 2^160
  | .bool, n | .ack, n => if n = 0 then 0 else 1
  | _, n => n

/-- One position of an ABI signature. With `count` it is a static array and
    stands for that many consecutive values. -/
structure Slot where
  name : String := ""
  ty : Ty
  wire : Wire
  count : Option Nat := none
  deriving Repr, DecidableEq

def Slot.abi (s : Slot) : String :=
  s.wire.abi ++ match s.count with | none => "" | some n => s!"[{n}]"

def Slot.accepts (s : Slot) (n : Nat) : Bool := s.ty.has n && s.wire.carries n

/-- The type of every single value, with arrays written out. -/
def flat (slots : List Slot) : List Slot :=
  slots.flatMap fun s => List.replicate (s.count.getD 1) {s with count := none}

def accepts (slots : List Slot) (values : List Nat) : Bool :=
  (flat slots).length == values.length && ((flat slots).zip values).all fun (s,n) => s.accepts n

def canonical (name : String) (slots : List Slot) : String :=
  name ++ "(" ++ String.intercalate "," (slots.map Slot.abi) ++ ")"

/-- Facts about the current call, fixed at entry. `balance` is the ether of
    this contract and includes `value`. -/
inductive Ambient where
  | sender | self | value | balance | time
  deriving Repr, DecidableEq

inductive Op where
  | add | sub | mul | div | mod | pow
  | eq | lt | le
  deriving Repr, DecidableEq

/-- Expressions denote numbers. Conditions denote one or zero. -/
inductive Expr where
  | lit (n : Nat)
  | var (i : Nat)
  | ctx (a : Ambient)
  /-- The value at entry. Updates of the same transition are never visible. -/
  | read (table : String) (keys : List Expr)
  | op (o : Op) (x y : Expr)
  /-- Only the selected branch has to be defined. -/
  | ite (c x y : Expr)
  deriving Repr

-- Lean cannot derive equality for a type nested in `List`.
mutual
def Expr.same : Expr → Expr → Bool
  | .lit a, .lit b => a == b
  | .var a, .var b => a == b
  | .ctx a, .ctx b => a == b
  | .read t ks, .read t' ks' => t == t' && sameAll ks ks'
  | .op o x y, .op o' x' y' => o == o' && x.same x' && y.same y'
  | .ite c x y, .ite c' x' y' => c.same c' && x.same x' && y.same y'
  | _, _ => false
def sameAll : List Expr → List Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => a.same b && sameAll as bs
  | _, _ => false
end

mutual
theorem Expr.same_iff : ∀ a b : Expr, a.same b = true ↔ a = b
  | .lit _, b | .var _, b | .ctx _, b => by cases b <;> simp [Expr.same]
  | .read t ks, b => by
    cases b <;> simp [Expr.same]
    rw [sameAll_iff]
    simp
  | .op o x y, b => by
    cases b <;> simp [Expr.same]
    rw [Expr.same_iff x,Expr.same_iff y]
    simp [and_assoc]
  | .ite c x y, b => by
    cases b <;> simp [Expr.same]
    rw [Expr.same_iff c,Expr.same_iff x,Expr.same_iff y]
    simp [and_assoc]
theorem sameAll_iff : ∀ as bs : List Expr, sameAll as bs = true ↔ as = bs
  | [], bs => by cases bs <;> simp [sameAll]
  | a :: as, bs => by
    cases bs <;> simp [sameAll]
    rw [Expr.same_iff a,sameAll_iff as]
end

instance : DecidableEq Expr := fun a b => decidable_of_iff _ (Expr.same_iff a b)

namespace Expr
def ne (x y : Expr) : Expr := .ite (.op .eq x y) (.lit 0) (.lit 1)
def not (x : Expr) : Expr := .ite x (.lit 0) (.lit 1)
def and (x y : Expr) : Expr := .ite x y (.lit 0)
def or (x y : Expr) : Expr := .ite x (.lit 1) y
end Expr

/-- What `= ?`, `min ?` and `max ?` ask for. -/
inductive Choice where
  | only | least | greatest
  deriving Repr, DecidableEq

inductive Change where
  | set (value : Expr)
  | add (value : Expr)
  | sub (value : Expr)
  /-- The invariants determine the final value. -/
  | solve (choice : Choice)
  deriving Repr, DecidableEq

inductive Reason where
  | empty
  /-- The call ends with INVALID. It returns nothing, as with `empty`, but takes all gas. Old Solidity fails like this. -/
  | invalid
  | text (message : String)
  | error (name : String) (args : List Expr)
  /-- What the contract said that was called and failed. It stands only at a call. -/
  | passed
  deriving Repr, DecidableEq

/-- What is known about the code behind an address. The meaning of a call never
    depends on it. A proof about several contracts does. -/
inductive Trust where
  | abi
  /-- `law` is a condition on the arguments followed by the results. Nobody has proved it. -/
  | assumed (name : String) (law : Expr)
  | certified (name : String)
  deriving Repr, DecidableEq

structure Signature where
  name : String
  inputs : List Slot
  outputs : List Slot
  view : Bool
  payable : Bool := false
  /-- The caller cuts every value of the answer to its type, see `Decoding.answers`. -/
  wide : Bool := false
  deriving Repr, DecidableEq

def Signature.canonical (s : Signature) : String := Spec.canonical s.name s.inputs

inductive Step where
  /-- Name a value. An undefined expression fails the method. -/
  | bind (value : Expr)
  /-- Name the number selected by `test`, which sees the candidate as the next variable. -/
  | choose (choice : Choice) (test : Expr)
  | require (test : Expr) (why : Reason)
  | write (table : String) (keys : List Expr) (change : Change)
  | emit (event : String) (args : List Expr)
  /-- Results become the next variables. While the call runs, every entry to
      this contract is rejected, except the methods in `during`. If the call
      fails, the method fails with `why`, which reads the same values as `args`. -/
  | call (target : Expr) (method : Signature) (args : List Expr) (value : Expr)
      (trust : Trust) (during : List String) (why : Reason)
  /-- Pay ether without calldata. The code of the receiver runs, so methods can stay open as during a call. With `gas`, the code
      names at most this much gas for the other contract, as `transfer` and `send` of Solidity do with 2300. -/
  | send (target value : Expr) (gas : Option Nat) (during : List String) (why : Reason)
  /-- Deploy a contract of this package. Its address becomes the next variable. -/
  | create (contract : String) (inputs : List Slot) (args : List Expr) (value : Expr) (why : Reason)
  deriving Repr, DecidableEq

/-- The source line and the names of the new variables are for diagnostics only. -/
inductive Body where
  /-- The end of a block. Execution continues after it. -/
  | stop
  | ret (values : List Expr)
  | step (line : Nat) (names : List String) (s : Step) (rest : Body)
  /-- Names bound inside a branch are not visible in `rest`. -/
  | branch (line : Nat) (test : Expr) (yes no rest : Body)
  /-- A transition used by another one. `body` sees only `args`. Its results
      become the next variables of `rest`. -/
  | inline (line : Nat) (name : String) (names : List String) (args : List Expr) (body rest : Body)
  deriving Repr, DecidableEq

structure Method where
  name : String
  inputs : List Slot := []
  outputs : List Slot := []
  view : Bool := false
  payable : Bool := false
  body : Body
  line : Nat := 0
  /-- The name in the ABI, if it is another one. -/
  abi : Option String := none
  deriving Repr, DecidableEq

def Method.canonical (m : Method) : String := Spec.canonical (m.abi.getD m.name) m.inputs

/-- A function from keys to numbers, zero at first. Without keys it is a scalar.
    Tables of one `group` are the fields of one record. -/
structure Table where
  name : String
  group : String := name
  keys : List Ty := []
  value : Ty
  deriving Repr, DecidableEq

inductive Rule where
  | holds (test : Expr)
  /-- The variables of `test` are the keys. -/
  | every (keys : List Ty) (test : Expr)
  /-- For each object of `outer`, `part` adds up to `total` over all objects of `keys`. The variables of `total` are the
  keys of `outer`, and `part` has the keys of the sum behind them. -/
  | sum (outer keys : List Ty) (part total : Expr)
  /-- The fraction never decreases. Compared exactly, without rounding. -/
  | grows (num den : Expr)
  deriving Repr, DecidableEq

/-- The first `n` variables. -/
def vars (n : Nat) : List Expr := (List.range n).map .var

/-- The sum over a whole table, the most frequent one. -/
def Rule.whole (table : String) (keys : List Ty) (total : Expr) : Rule := .sum [] keys (.read table (vars keys.length)) total

/-- The table, its keys and the total, if the rule is the sum over a whole table. -/
def Rule.whole? : Rule → Option (String × List Ty × Expr)
  | .sum [] keys (.read table ks) total => if ks = vars keys.length then some (table,keys,total) else none
  | _ => none

theorem Rule.whole?_whole (table : String) (keys : List Ty) (total : Expr) :
    (whole table keys total).whole? = some (table,keys,total) := by simp [whole,whole?]

theorem Rule.whole?_eq {r : Rule} {table : String} {keys : List Ty} {total : Expr} (h : r.whole? = some (table,keys,total)) :
    r = .whole table keys total := by
  unfold whole? at h
  split at h
  · split at h
    · next e => cases h; rw [e]; rfl
    · cases h
  · cases h

structure Invariant where
  line : Nat := 0
  rule : Rule
  deriving Repr, DecidableEq

/-- A rule that should follow from the specification without being a part of it. -/
structure Claim where
  line : Nat := 0
  rule : Rule
  /-- The methods, by signature, that may lower the fraction of `Rule.grows`. -/
  except : List String := []
  deriving Repr, DecidableEq

structure Event where
  name : String
  inputs : List (Slot × Bool)
  deriving Repr, DecidableEq

def Event.canonical (e : Event) : String := Spec.canonical e.name (e.inputs.map Prod.fst)

structure ErrorDecl where
  name : String
  inputs : List Slot
  deriving Repr, DecidableEq

def ErrorDecl.canonical (e : ErrorDecl) : String := Spec.canonical e.name e.inputs

/-- How a contract that exists already reads its arguments, and the answers of others. Newer compilers refuse calldata that is too short, and a value
    that does not fit its type. A source says otherwise only for code of others. -/
structure Decoding where
  /-- Missing bytes of the arguments of a call count as zeros, as in solc up to 0.4 and Vyper up to 0.2. Strings still have
      to lie inside of the calldata. -/
  short : Bool := false
  /-- The same for the arguments of the constructor, as in solc up to 0.4 and in every Vyper. -/
  created : Bool := false
  /-- A value outside of its type is cut to it, see `Wire.cut`, as in solc 0.5 to 0.7. -/
  wide : Bool := false
  /-- The same for the answers of other contracts that are not certified, as in solc up to 0.7 and Vyper 0.2. An
      assumption about such an answer speaks of the values after the cut. -/
  answers : Bool := false
  deriving Repr, DecidableEq

end Hence.Core.Spec

/-- An amount of ether that a contract owes. -/
inductive Hence.Core.Spec.Due where
  /-- A value that depends on fields without keys. -/
  | value (e : Expr)
  /-- The sum of `part` over all objects of these types. -/
  | sum (keys : List Ty) (part : Expr)
  deriving Repr, DecidableEq

/-- What a contract owes in ether, as the source writes it on the left of `<= self.balance`. A source has one such line,
    which names everything: two lines could both be true while the ether covers only one of them. -/
structure Hence.Core.Spec.Owed where
  line : Nat := 0
  due : Due
  deriving Repr, DecidableEq

/-- One contract. -/
structure Hence.Core.Spec where
  name : String
  tables : List Spec.Table := []
  invariants : List Spec.Invariant := []
  events : List Spec.Event := []
  errors : List Spec.ErrorDecl := []
  creation : Spec.Method
  methods : List Spec.Method := []
  /-- Plain ether transfers, with empty calldata. -/
  receive : Option Spec.Method := none
  decoding : Spec.Decoding := {}
  /-- `receive` also answers every call that names no method. -/
  any : Bool := false
  /-- The contract always has at least this much ether. The line does not stand among the invariants, because the fields
      alone do not decide it. -/
  owes : Option Spec.Owed := none
  deriving Repr, DecidableEq

namespace Hence.Core.Spec

/-- The gas that the sends of the body name. -/
def Body.caps : Body → List Nat
  | .stop | .ret _ => []
  | .step _ _ (.send _ _ (some g) _ _) rest => g :: rest.caps
  | .step _ _ _ rest => rest.caps
  | .branch _ _ yes no rest => yes.caps ++ no.caps ++ rest.caps
  | .inline _ _ _ _ body rest => body.caps ++ rest.caps

end Hence.Core.Spec

/-- The gas that sends of the contract name. Only such a send may give the other contract less than all gas. -/
def Hence.Core.Spec.caps (p : Hence.Core.Spec) : List Nat :=
  (p.creation :: p.methods ++ p.receive.toList).flatMap (·.body.caps)

/-- The method for calldata that names no other one. -/
def Hence.Core.Spec.receiver (p : Hence.Core.Spec) : Option Hence.Core.Spec.Method := if p.any then p.receive else none
