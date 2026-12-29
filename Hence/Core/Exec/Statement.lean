import Hence.Core.Exec.Abi
import Hence.Core.Spec.Limit
import Hence.Core.Storage.Represent
import Hence.World.Series

/-! What a Core certificate says about one entry into the contract. -/
namespace Hence.Core
open EVM World World.Execution

/-- What one storage word says about a value. A number can use one word, a pair of limbs or an escape. A string has one
word for its length in bytes and one for every 32 bytes, with zeros behind its end. -/
inductive Piece where
  | whole
  /-- A single coordinate of a finite table, in a fixed word. Width is a proposal checked against the specification. -/
  | lane (key width : Nat)
  | limbLow
  | limbHigh
  /-- A shared field holds the value or an escape code. The second word is zero
  for a direct value and holds the entire integer for an escape. -/
  | compact
  | spill
  | length
  | word (i : Nat)
  /-- A string in its slot as Solidity keeps it: up to 31 bytes from the left and twice the length in the lowest byte. A
  longer string leaves twice its length plus one there. -/
  | head
  /-- The words of a string longer than 31 bytes as Solidity keeps them behind the hash of the slot of its head. The cell
  has one key more than the table: the last one says which word. A string that fits its slot leaves them zero. -/
  | long
  deriving DecidableEq, Repr

/-- The escape code itself is representable, in the second word. -/
def Piece.escape : Nat := 2^65 - 1

def Piece.of : Piece → Nat → Nat
  | .whole, v | .lane _ _, v => v
  | .limbLow, v => v % modulus
  | .limbHigh, v => v / modulus
  | .compact, v => if v < Piece.escape then v else Piece.escape
  | .spill, v => if v < Piece.escape then 0 else v
  | .length, v => (Abi.unpack v).length
  | .word i, v => read 32 ((Abi.unpack v).drop (32*i))
  | .head, v => if (Abi.unpack v).length < 32 then read 32 (Abi.unpack v) + 2*(Abi.unpack v).length
    else 2*(Abi.unpack v).length + 1
  | .long, _ => 0

/-- The keys of the table at a cell with these keys. -/
def Piece.keys : Piece → List Nat → List Nat
  | .long, ks => ks.dropLast
  | .lane k _, _ => [k]
  | _, ks => ks

def Piece.isLane : Piece → Bool
  | .lane .. => true
  | _ => false

/-- Code holes and ordinary table entries have identical physical and logical keys. -/
def Piece.plain (p : Piece) := p != .long && !p.isLane

/-- What this part holds in a cell with keys `ks` for the value `v`. -/
def Piece.at (p : Piece) (ks : List Nat) (v : Nat) : Nat := match p with
  | .long => if (Abi.unpack v).length < 32 then 0 else read 32 ((Abi.unpack v).drop (32 * ks.getLast?.getD 0))
  | p => p.of v

/-- The words that a value of this type needs. All of them together determine it, see `Package.placed_same`. -/
def Spec.Ty.pieces : Spec.Ty → List Piece
  | .text most => .length :: (List.range ((most+31)/32)).map .word
  | _ => [.whole]

/-- Where one part of a table lives: a storage family, a field of its records, and the lowest bit in this word. A word can
hold several values, as with Solidity. -/
structure Place where
  entry : Nat
  field : Nat := 0
  part : Piece := .whole
  shift : Nat := 0
  deriving DecidableEq, Repr


/-- Mathematics of this contract that stands in a contract of its own. `calls` are the places of the
STATICCALL instructions that ask it. The code was built for this address. -/
structure LibraryAt where
  address : Nat
  runtime : EVM.Bytes
  calls : List Nat
  deriving DecidableEq

/-- Bytes of the code that the constructor fills with an entry of a table, as a number. The entry never changes afterwards. -/
structure Hole where
  start : Nat
  field : String
  keys : List Nat := []
  bytes : Nat := 32
  part : Piece := .whole
  deriving DecidableEq, Repr

/-- The approved specification, the candidate bytes and the compiler's choice
of a storage layout and gas bounds. -/
structure Package where
  spec : Core.Spec
  runtime : EVM.Bytes
  layout : Storage.Layout
  places : List (String × Place)
  /-- Gas bound of each method, by canonical signature. It also covers calls
  with this selector whose arguments do not decode. -/
  gas : List (String × Nat)
  /-- Gas bound of every other input. -/
  idle : Nat
  /-- The gas one transaction may use (EIP-7825). Every bound has to fit it, except for the methods in `unbounded`, see
      `Affordable`. -/
  block : Nat := 16777216
  /-- The transient word that is nonzero while the contract waits for another
  one. A contract without external calls needs none. -/
  guard : Option Nat := none
  /-- The methods that stay open for a value of the guard. All are closed for
  every other nonzero value. -/
  windows : List (Nat × List String) := []
  /-- The initcode of each contract that `create` names, without arguments. -/
  children : List (String × EVM.Bytes) := []
  /-- `some n` if the code relies on block times below `2^n`. Then this is a
  hypothesis of the guarantee. Otherwise it holds for every block time. -/
  clock : Option Nat := none
  /-- The specifications behind the names of certified endpoints. What they say about an answer
  is a premise here. The certificate of a family proves it from the packages of the callees. -/
  peers : List (String × Core.Spec) := []
  /-- The assumptions about the answers of others that the proof may use, by name. Each one is a
  premise of the guarantee. -/
  laws : List String := []
  /-- Bounds of tables that the proof may use. The certificate proves that every history keeps them. -/
  limits : List Spec.Limit := []
  /-- The libraries that the code asks. That their bytes are there is a premise of the guarantee, see
  `Package.Served`. What they compute is not. The gas bounds include their gas. -/
  libraries : List LibraryAt := []
  /-- Methods whose bound in `gas` does not have to fit a transaction, for code of others whose loops can be long. So no amount of
  gas that anybody has is known to be enough for them. The report shows no bound, and each of them has a proof that some call
  succeeds, see `Affordable` and `Package.Usable`. -/
  unbounded : List String := []
  /-- Fields that stand in the code and not in the storage. What `runtime` has there does not count. -/
  holes : List Hole := []

namespace Package
variable (P : Package)

/-- The runtime, whatever stands in the holes. -/
def Image (code : EVM.Bytes) : Prop :=
  code.length = P.runtime.length ∧
  ∀ i, (∀ h ∈ P.holes, i < h.start ∨ h.start+h.bytes ≤ i) → code[i]? = P.runtime[i]?

/-- Each hole holds its entry. -/
def Fixed (code : EVM.Bytes) (s : Spec.State) : Prop :=
  ∀ h ∈ P.holes, read h.bytes (code.drop h.start) = h.part.of (s h.field h.keys)

variable {P} in
/-- Without holes the code is the runtime. -/
theorem image_iff (none_ : P.holes = []) {code : EVM.Bytes} : P.Image code ↔ code = P.runtime := by
  refine ⟨fun h => List.ext_getElem? fun i => h.2 i ?_,fun h => h ▸ ⟨rfl,fun _ _ => rfl⟩⟩
  rw [none_]; exact nofun

/-- Computed: a byte outside the holes is another one, or the length is. -/
def differs (code : EVM.Bytes) : Bool :=
  code.length != P.runtime.length ||
    ((code.zip P.runtime).zipIdx.any fun ((a,b),i) => a != b && P.holes.all fun h => i < h.start || h.start+h.bytes ≤ i)

variable {P} in
theorem differs_image {code : EVM.Bytes} (h : P.differs code = true) (img : P.Image code) : False := by
  simp only [differs,Bool.or_eq_true,bne_iff_ne,List.any_eq_true] at h
  rcases h with size | ⟨⟨⟨a,b⟩,i⟩,m,other⟩
  · exact size img.1
  · simp only [Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at other
    have at_ := (List.mem_zipIdx_iff_getElem?.mp m)
    rw [List.getElem?_zip_eq_some] at at_
    have same := img.2 i other.2
    rw [at_.1,at_.2] at same
    exact other.1 (Option.some.inj same)

theorem image_self : P.Image P.runtime := ⟨rfl,fun _ _ => rfl⟩

variable {P} in
theorem fixed_none (none_ : P.holes = []) (code : EVM.Bytes) (s : Spec.State) : P.Fixed code s := by
  unfold Fixed; rw [none_]; exact nofun

variable {P} in
theorem Image.solid {code : EVM.Bytes} (h : P.Image code) (some_ : P.runtime ≠ []) : code ≠ [] := fun e =>
  some_ (List.length_eq_zero_iff.mp (h.1.symm.trans (by rw [e]; rfl)))


/-- The source says how much ether the contract has at least, and no transaction is sent by an account that holds this code. The machine
takes no code that begins with 0xef. An account that lets another contract speak for it (EIP-7702) has such bytes, and its
owner sends transactions. No field stands in the first byte. -/
def CountsEther : Prop := P.spec.owes ≠ none ∧ P.runtime.head? ≠ some 0xef ∧ ∀ h ∈ P.holes, 0 < h.start
/-- No proof used anything about the answers of other contracts. -/
def Unaided : Prop := P.peers = [] ∧ P.laws = [] ∧ P.libraries = []

instance : Decidable P.Unaided := inferInstanceAs (Decidable (_ ∧ _))

/-- The block times the package is certified for. -/
def Ticks (now : Nat) : Prop := ∀ n, P.clock = some n → now < 2^n

/-- What lives in this field of this family. -/
def among (entry field : Nat) : List (String × Place) :=
  P.places.filter fun p => p.2.entry = entry ∧ p.2.field = field

/-- The word a logical state prescribes for a storage cell: every value that lives there, at its bits. All other
bits are zero. -/
def cells (s : Spec.State) (c : Storage.Cell) : Nat :=
  (P.among c.entry c.field).foldr (fun (t,p) w => p.part.at c.keys (s t (p.part.keys c.keys)) <<< p.shift ||| w) 0

/-- An ordinary part has the keys of its cell and its value as `Piece.of` gives it. -/
theorem _root_.Hence.Core.Piece.at_plain {p : Piece} (h : p.plain = true) (ks : List Nat) (v : Nat) :
    p.keys ks = ks ∧ p.at ks v = p.of v := by
  cases p with
  | long | lane _ _ => contradiction
  | whole | compact | spill | limbLow | limbHigh => exact ⟨rfl,rfl⟩
  | length => exact ⟨rfl,rfl⟩
  | word i => exact ⟨rfl,rfl⟩
  | head => exact ⟨rfl,rfl⟩

/-- So with only ordinary parts a cell holds what `Piece.of` gives for the values that live there. -/
theorem cells_plain (h : ∀ x ∈ P.places, x.2.part.plain = true) (s : Spec.State) (c : Storage.Cell) :
    P.cells s c = (P.among c.entry c.field).foldr (fun (t,p) w => p.part.of (s t c.keys) <<< p.shift ||| w) 0 := by
  unfold cells
  have sub : ∀ x ∈ P.among c.entry c.field, x ∈ P.places := fun x m => (List.mem_filter.mp m).1
  generalize P.among c.entry c.field = xs at sub ⊢
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have plain := Piece.at_plain (h x (sub x List.mem_cons_self)) c.keys
    obtain ⟨t,p⟩ := x
    rw [List.foldr_cons,List.foldr_cons,ih fun y m => sub y (List.mem_cons_of_mem _ m)]
    dsimp only at plain ⊢
    rw [(plain 0).1,(plain _).2]

/-- `asked` lists every preimage hashed in the whole history. -/
def Stands [Hash] (asked : List EVM.Bytes) (a : Address) (j : State) (s : Spec.State) (left : Nat → Nat := fun _ => 0) : Prop :=
  Storage.Represents P.layout asked (j.ledger.state.current a) (P.cells s) left

/-- The bound of a call that `receive` answers. -/
def bare : Nat := if P.spec.receive.isSome then (P.gas.lookup "receive()").getD 0 else P.idle

def claim (data : EVM.Bytes) : Nat :=
  match Abi.target P.spec data with
  | some m => (P.gas.lookup m.canonical).getD 0
  | none => if data = [] ∨ P.spec.receiver.isSome = true then P.bare else P.idle

end Package

/-- The facts of a call that a specification can mention. -/
def ctx (j : State) (f : World.Frame) : Spec.Ctx where
  sender := f.sender.val
  self := f.owner.val
  value := f.value
  balance := j.ledger.balance f.owner
  time := j.ledger.state.timestamp.val

/-- A successful entry touches nothing but the storage and logs of the owner. -/
structure Kept (a : Address) (j k : State) : Prop where
  code : k.ledger.code = j.ledger.code
  balance : k.ledger.balance = j.ledger.balance
  nonce : k.ledger.nonce = j.ledger.nonce
  time : k.ledger.state.timestamp = j.ledger.state.timestamp
  others : ∀ b, b ≠ a → k.ledger.state.current b = j.ledger.state.current b ∧
    k.ledger.state.transient b = j.ledger.state.transient b
  transient : k.ledger.state.transient a = j.ledger.state.transient a

def writes (p : Core.Spec) : Spec.Input → Bool
  | .method sig _ => (p.methods.find? (·.canonical == sig)).any (!·.view)
  | .plain => p.receive.isSome
  | .invalid => false

/-- How a call ends that fails for this reason. INVALID takes all gas. The others leave what the call has not used. -/
def Abi.exit (p : Core.Spec) : Spec.Failure → World.Exit
  | .invalid => .exception
  | why => .reverted (Abi.failure p why)

namespace Abi
variable {p : Core.Spec} {why : Spec.Failure}

theorem exit_fails : (exit p why).success = false := by cases why <;> rfl

theorem exit_returned {bs : EVM.Bytes} : exit p why ≠ .returned bs := by cases why <;> nofun

theorem exit_data : World.Calls.data (exit p why) = failure p why := by cases why <;> rfl

theorem exit_reverted {bs : EVM.Bytes} : .reverted bs = exit p why ↔ why ≠ .invalid ∧ bs = failure p why := by
  cases why <;> simp [exit]

theorem exit_exception : .exception = exit p why ↔ why = .invalid := by cases why <;> simp [exit]

end Abi

/-- The only outcomes of an entry in the state `s`, and the state after it.
There is no other way to fail than those listed here. An entry that returns or reverts has used at most
its bound (`paid`), however much gas it got. -/
inductive Package.Meets (P : Package) [Hash] (asked : List EVM.Bytes) (j : State) (f : World.Frame)
    (s : Spec.State) (o : Outcome) : Spec.State → Prop where
  /-- Too little gas for this method. Above the bound this is impossible. -/
  | short (low : f.gas < P.claim f.data)
      (out : o = ⟨j,.exception,0,[]⟩) : Meets P asked j f s o s
  /-- A method that is not declared as a view was called statically. -/
  | static (ro : f.readOnly = true) (writes : writes P.spec (Abi.input P.spec f.data) = true)
      (out : o = ⟨j,.exception,0,[]⟩) : Meets P asked j f s o s
  /-- The specification fails, for this reason. -/
  | failed (why : Spec.Failure)
      (flow : (P.spec.enter s (ctx j f) (Abi.input P.spec f.data)).Permits [] (.failure why))
      (exit : o.exit = Abi.exit P.spec why) (back : o.pending = j)
      (seen : o.observed = []) (paid : why ≠ .invalid → f.gas ≤ o.gasLeft + P.claim f.data) : Meets P asked j f s o s
  | done (r : Spec.Outcome)
      (flow : (P.spec.enter s (ctx j f) (Abi.input P.spec f.data)).Permits [] (.success r))
      (exit : o.exit = .returned
        (Abi.encode (Abi.outputs P.spec (Abi.input P.spec f.data)) r.values))
      (logs : o.pending.ledger.state.logs =
        j.ledger.state.logs ++ r.logs.map (Abi.log P.spec f.owner.val))
      (stands : ∀ left, P.Stands asked f.owner j s left → P.Stands asked f.owner o.pending r.state left) (kept : Kept f.owner j o.pending)
      (seen : o.observed = []) (paid : f.gas ≤ o.gasLeft + P.claim f.data) : Meets P asked j f s o r.state

end Hence.Core
