import Hence.Core.Exec.Statement
import Hence.Core.Spec.Computed
import Hence.Core.Spec.Keys

/-! Where the fields of a specification are in the storage, as computed from the package. -/
namespace Hence.Core
open EVM

/-- The family has this field, and an entry for all keys of these types. A key without a bound is a word. -/
def _root_.Hence.Core.Storage.Entry.hosts (keys : List Spec.Ty) (field : Nat) : Storage.Entry → Bool
  | .scalar slots => keys.isEmpty && field < slots.length
  | .direct banks bits => (match keys with | [k] => k.bound.getD modulus ≤ 2^bits | _ => false) && field < banks.length
  | .hashed _ widths fields => keys.length == widths.length && field < fields &&
      (keys.zip widths).all fun (k,w) => k.bound.getD modulus ≤ 256^w
  | .chain first rest => keys.length == (first.dims.map (·.count) ++ Storage.limits rest).length && field == 0 &&
      (keys.zip (first.dims.map (·.count) ++ Storage.limits rest)).all fun (k,n) => k.bound.getD modulus ≤ n

/-- The family has as many keys as the table, and each of them is a word at most. -/
def _root_.Hence.Core.Storage.Entry.takes (keys : Nat) : Storage.Entry → Bool
  | .scalar _ => keys == 0
  | .direct _ bits => keys == 1 && bits ≤ 256
  | .hashed _ widths _ => widths.length == keys && widths.all (· ≤ 32)
  | .chain first rest => (first.dims.map (·.count) ++ Storage.limits rest).length == keys &&
      (first.dims.map (·.count) ++ Storage.limits rest).all (· ≤ modulus)

/-- The key that a part has besides those of its table: the index of a word of a long string. -/
def Piece.extra : Piece → Spec.Ty → List Spec.Ty
  | .long, .text most => [.index ((most+31)/32)]
  | _, _ => []

/-- This place belongs to a table of the specification and has the keys of this table, and the words of a long string one
    more. -/
def Package.owns (P : Package) (name : String) (p : Place) : Bool :=
  P.spec.tables.any fun t => t.name == name &&
    (P.layout.entries[p.entry]?).any (·.takes (t.keys.length + (p.part.extra t.value).length))

/-- No place is for something that the specification does not know. -/
def Package.tabled (P : Package) : Bool := P.places.all fun (name,p) => P.owns name p

/-- The parts that may hold the values of a type together. A string may also live as Solidity keeps it: up to 31 bytes in
    one slot, a longer one with its length there and its words behind the hash of the slot. -/
def Spec.Ty.forms (t : Spec.Ty) : List (List Piece) :=
  t.pieces :: match t with
    | .text most => [if most < 32 then [.head] else [.head,.long]]
    | _ => []

/-- This part of the table has a cell of its own for every key, and the words of a long string for every index. -/
def Package.hosts (P : Package) (t : Spec.Table) (part : Piece) : Bool :=
  P.places.any fun (name,p) => name == t.name && p.part == part &&
    (P.layout.entries[p.entry]?).any (·.hosts (t.keys ++ part.extra t.value) p.field)

/-- The table has a cell of its own, and one that holds strings has a cell of its own for the length and for each word,
    or one slot as Solidity keeps a short string. -/
def Package.placed (P : Package) (t : Spec.Table) : Bool :=
  t.value.forms.any fun parts => parts.all (P.hosts t)

/-- So many bits hold every value of this type. A number without a bound needs a word of its own. -/
def Spec.Ty.bits (t : Spec.Ty) : Nat := match t.bound with
  | some b => (b-1).log2+1
  | none => 256

/-- How many bits of its word this place takes. -/
def Package.room (P : Package) (T : String) (p : Place) : Nat := match p.part with
  | .whole => ((P.spec.tables.find? (·.name == T)).map (·.value.bits)).getD 256
  | _ => 256

/-- These two places share no bit. -/
def Package.apart (P : Package) (x y : String × Place) : Bool :=
  x.2.entry != y.2.entry || x.2.field != y.2.field ||
    x.2.shift + P.room x.1 x.2 ≤ y.2.shift || y.2.shift + P.room y.1 y.2 ≤ x.2.shift

/-- The invariant determines a table without keys from others that have cells and no keys. -/
def Package.fixes (P : Package) (t : Spec.Table) (i : Spec.Invariant) : Bool :=
  i.rule.fixes t.name fun T => T != t.name && P.spec.tables.any fun u => u.name == T && u.keys.isEmpty && P.placed u

/-- A table without keys that some invariant determines from others. -/
def Package.computed (P : Package) (t : Spec.Table) : Bool :=
  t.keys.isEmpty && P.spec.invariants.any (P.fixes t)

/-- A number that no value of this expression exceeds in a typed state: a number itself, or the bound of the type of a table
    without keys, as the length of a list has. -/
def Spec.Expr.cap (tables : List Spec.Table) : Spec.Expr → Option Nat
  | .lit m => some m
  | .read T [] => (tables.find? fun u => u.name == T && u.keys.isEmpty).bind (·.value.bound)
  | _ => none

/-- An invariant `each r: T, r < m || r.f == 0` about a table of one key, with the key types of the table, where `m` is a
    number or a table without keys of a bounded type: it is zero from the bound on. -/
def Spec.Rule.zeroFrom (t : String) (keys : List Spec.Ty) (tables : List Spec.Table) : Spec.Rule → Option Nat
  | .every tys (.ite (.op .lt (.var 0) e) (.lit 1) (.op .eq (.read t' [.var 0]) (.lit 0))) =>
    if t' = t ∧ tys = keys ∧ tys.length = 1 then e.cap tables else none
  | _ => none

/-- An entry with one key whose row has a place for each key below `m`, as an array of a fixed size has. -/
def roomIn (m field : Nat) : List Nat → Bool
  | [n] => m ≤ n && field == 0
  | _ => false

theorem roomIn_one {m field : Nat} : ∀ {cs : List Nat}, roomIn m field cs = true → ∃ n, cs = [n] ∧ m ≤ n ∧ field = 0
  | [n], h => by simp only [roomIn,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h; exact ⟨n,rfl,h⟩
  | [], h | _::_::_, h => by simp [roomIn] at h

def _root_.Hence.Core.Storage.Entry.room (m field : Nat) : Storage.Entry → Bool
  | .chain first rest => roomIn m field (first.dims.map (·.count) ++ Storage.limits rest)
  | _ => false

/-- A table of one key that an invariant makes zero from some key on, with a place for every key below it. Keys from there
    on need no cell: in a valid state their value is zero. -/
def Package.capped (P : Package) (t : Spec.Table) : Bool :=
  decide (t.value.pieces = [.whole]) && P.spec.invariants.any fun i => (i.rule.zeroFrom t.name t.keys P.spec.tables).any fun m =>
    P.places.any fun (name,p) => name == t.name && p.part == .whole && (P.layout.entries[p.entry]?).any (·.room m p.field)

/-- Every table has cells, or follows from others by an invariant, or has cells below a key from which an invariant makes it
zero. A table with neither would be missing in what
`Stands` and `Valid` say together, see `Package.housed_same`. Two parts never share a bit, every part ends within its
word, and nothing else has a cell. Every method keeps the keys of its writes within their types, see `Spec.Keyed`. -/
def Package.housed (P : Package) : Bool :=
  decide (P.places.map fun p => (p.1,p.2.part)).Nodup &&
    (decide (P.places.Pairwise (P.apart · ·)) && P.places.all fun (T,p) => p.shift + P.room T p ≤ 256) &&
    (P.spec.keyed && P.tabled && P.spec.tables.all fun t => P.placed t || P.computed t || P.capped t)

theorem Package.housed_keyed {P : Package} (ok : P.housed = true) : P.spec.keyed = true := by
  simp only [Package.housed,Bool.and_eq_true] at ok
  exact ok.2.1.1

theorem Package.housed_owns {P : Package} (ok : P.housed = true) {T : String} {p : Place} (here : (T,p) ∈ P.places) :
    P.owns T p = true := by
  simp only [Package.housed,Bool.and_eq_true] at ok
  exact List.all_eq_true.mp ok.2.1.2 _ here

/-- The tables without cells, with the invariant that determines each. -/
def Package.unplaced (P : Package) : List (String × Spec.Invariant) :=
  (P.spec.tables.filter fun t => !P.placed t).filterMap fun t => (P.spec.invariants.find? (P.fixes t)).map (t.name,·)

/-- The tables without cells, with the value that the invariant gives them. -/
def Package.recipes (P : Package) : List (String × Spec.Expr) :=
  P.unplaced.filterMap fun (t,i) => (i.rule.solve t).map (t,·)

end Hence.Core
