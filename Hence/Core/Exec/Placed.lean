import Hence.Core.Exec.Statement
import Hence.Core.Spec.Computed
import Hence.Core.Spec.Keys
import Hence.Core.Spec.Bounds
import Hence.Core.Spec.Leaves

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

/-- This place belongs to a table of the specification and has the keys of this table. -/
def Package.owns (P : Package) (name : String) (p : Place) : Bool :=
  P.spec.tables.any fun t => t.name == name && (P.layout.entries[p.entry]?).any (·.takes t.keys.length)

/-- No place is for something that the specification does not know. -/
def Package.tabled (P : Package) : Bool := P.places.all fun (name,p) => P.owns name p

/-- The table has a cell of its own, and one that holds strings has a cell of its own for the length and for each word. -/
def Package.placed (P : Package) (t : Spec.Table) : Bool :=
  t.value.pieces.all fun part => P.places.any fun (name,p) =>
    name == t.name && p.part == part && (P.layout.entries[p.entry]?).any (·.hosts t.keys p.field)

/-- So many bits hold every number below `b`. -/
def bitsBelow (b : Nat) : Nat := (b-1).log2+1

/-- How many bits of its word this place takes. The type of a table and the invariants limit its values. A number
without such a limit needs a word of its own. -/
def Package.room (P : Package) (T : String) (p : Place) : Nat := match p.part with
  | .whole => match P.spec.tables.filter (·.name == T) with
    | [t] => ((t.limit P.spec).map bitsBelow).getD 256
    | _ => 256
  | _ => 256

/-- What limits the keys of a table. -/
def Package.ranges (P : Package) (T : String) : List (List (Option Nat)) :=
  (P.spec.tables.filter (·.name == T)).map fun t => t.keys.map (·.bound)

/-- These two places share no bit. If they share a word, their tables have the same keys: an invariant limits a value
only for keys of the right types. -/
def Package.apart (P : Package) (x y : String × Place) : Bool :=
  x.2.entry != y.2.entry || x.2.field != y.2.field || (P.ranges x.1 == P.ranges y.1 &&
    (x.2.shift + P.room x.1 x.2 ≤ y.2.shift || y.2.shift + P.room y.1 y.2 ≤ x.2.shift))

/-- All keys of a table. There can be very many. -/
def Spec.keyLists : List Spec.Ty → List (List Nat)
  | [] => [[]]
  | t :: ts => (List.range (t.bound.getD EVM.modulus)).flatMap fun k => (keyLists ts).map (k :: ·)

theorem Spec.keyLists_mem {ts : List Spec.Ty} {ks : List Nat} (len : ks.length = ts.length)
    (small : ∀ x ∈ ks.zip ts, x.1 < x.2.bound.getD EVM.modulus) : ks ∈ keyLists ts := by
  induction ts generalizing ks with
  | nil => rw [List.eq_nil_of_length_eq_zero len]; exact List.mem_cons_self
  | cons t ts ih =>
    cases ks with
    | nil => cases len
    | cons k ks =>
      simp only [List.zip_cons_cons,List.forall_mem_cons] at small
      exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr small.1,List.mem_map.mpr ⟨ks,ih (Nat.succ.inj len) small.2,rfl⟩⟩

/-- The code holds every entry of the table. A table with more keys than there are holes is not looked at. -/
def Package.graven (P : Package) (t : Spec.Table) : Bool :=
  t.value.pieces == [.whole] && decide ((t.keys.map (·.bound.getD EVM.modulus)).prod ≤ P.holes.length) &&
    (Spec.keyLists t.keys).all fun ks => P.holes.any fun h => h.field == t.name && h.keys == ks && h.part == .whole

/-- No method writes a field that stands in the code. -/
def Package.engraved (P : Package) : Bool := P.holes.all fun h => P.spec.fixed h.field

/-- This table without keys has a cell or stands in the code, and is not `t`. -/
def Package.beside (P : Package) (t : Spec.Table) (T : String) : Bool :=
  T != t.name && P.spec.tables.any fun u => u.name == T && u.keys.isEmpty && (P.placed u || P.graven u)

/-- This table has cells for all of its objects, and these are its keys. -/
def Package.stored (P : Package) (T : String) (types : List Spec.Ty) : Bool :=
  types.all (·.bound.isSome) && P.spec.tables.any fun u => u.name == T && u.keys == types && P.placed u

/-- The invariant determines a table without keys from others that have cells or stand in the code: from some without keys by an equation, or
from all entries of one table with cells, whose sum it is. -/
def Package.fixes (P : Package) (t : Spec.Table) (i : Spec.Invariant) : Bool :=
  i.rule.fixes t.name (P.beside t) || i.rule.summed t.name (P.beside t) P.stored

/-- A table without keys that some invariant determines from others. -/
def Package.computed (P : Package) (t : Spec.Table) : Bool :=
  t.keys.isEmpty && P.spec.invariants.any (P.fixes t)

/-- Every table has cells, stands in the code or follows from others by an invariant. A table with neither would be missing in what
`Stands` and `Valid` say together, see `Package.housed_same`. Two parts never share a bit, every part ends within its
word, and nothing else has a cell. Every method keeps the keys of its writes within their types, see `Spec.Keyed`. -/
def Package.housed (P : Package) : Bool :=
  decide (P.places.map fun p => (p.1,p.2.part)).Nodup &&
    (decide (P.places.Pairwise (P.apart · ·)) && P.places.all fun (T,p) => p.shift + P.room T p ≤ 256) &&
    (P.spec.keyed && P.tabled && P.engraved && P.spec.tables.all fun t => P.placed t || P.graven t || P.computed t)

theorem Package.housed_keyed {P : Package} (ok : P.housed = true) : P.spec.keyed = true := by
  simp only [Package.housed,Bool.and_eq_true] at ok
  exact ok.2.1.1.1

theorem Package.housed_owns {P : Package} (ok : P.housed = true) {T : String} {p : Place} (here : (T,p) ∈ P.places) :
    P.owns T p = true := by
  simp only [Package.housed,Bool.and_eq_true] at ok
  exact List.all_eq_true.mp ok.2.1.1.2 _ here

theorem Package.housed_engraved {P : Package} (ok : P.housed = true) {h : Hole} (here : h ∈ P.holes) :
    P.spec.fixed h.field = true := by
  simp only [Package.housed,Bool.and_eq_true] at ok
  exact List.all_eq_true.mp ok.2.1.2 _ here

/-- The tables without cells, with the invariant that determines each. -/
def Package.unplaced (P : Package) : List (String × Spec.Invariant) :=
  (P.spec.tables.filter fun t => !P.placed t && !P.graven t).filterMap fun t => (P.spec.invariants.find? (P.fixes t)).map (t.name,·)

/-- The tables without cells, with the value that the invariant gives them. If it comes from the sum of a table, this
table and the expression for its sum stand there too. -/
def Package.recipes (P : Package) : List (String × Spec.Expr × Option (String × Spec.Expr)) :=
  P.unplaced.filterMap fun (t,i) => (i.rule.solve t).map (t,·,i.rule.whole?.map fun (T,_,total) => (T,total))

end Hence.Core
