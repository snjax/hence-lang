import Hence.Core.Exec.Statement
import Hence.Core.Spec.Computed

/-! Where the fields of a specification are in the storage, as computed from the package. -/
namespace Hence.Core
open EVM

/-- The family has this field, and an entry for all keys of these types. A key without a bound is a word. -/
def _root_.Hence.Core.Storage.Entry.hosts (keys : List Spec.Ty) (field : Nat) : Storage.Entry → Bool
  | .scalar slots => keys.isEmpty && field < slots.length
  | .direct banks bits => (match keys with | [k] => k.bound.getD modulus ≤ 2^bits | _ => false) && field < banks.length
  | .hashed _ widths fields => keys.length == widths.length && field < fields &&
      (keys.zip widths).all fun (k,w) => k.bound.getD modulus ≤ 256^w

/-- The table has a cell of its own, and one that holds strings has a cell of its own for the length and for each word. -/
def Package.placed (P : Package) (t : Spec.Table) : Bool :=
  t.value.pieces.all fun part => P.places.any fun (name,p) =>
    name == t.name && p.part == part && (P.layout.entries[p.entry]?).any (·.hosts t.keys p.field)

/-- The invariant determines a table without keys from others that have cells and no keys. -/
def Package.fixes (P : Package) (t : Spec.Table) (i : Spec.Invariant) : Bool :=
  i.rule.fixes t.name fun T => T != t.name && P.spec.tables.any fun u => u.name == T && u.keys.isEmpty && P.placed u

/-- A table without keys that some invariant determines from others. -/
def Package.computed (P : Package) (t : Spec.Table) : Bool :=
  t.keys.isEmpty && P.spec.invariants.any (P.fixes t)

/-- Every table has cells or follows from others by an invariant. A table with neither would be missing in what
`Stands` and `Valid` say together, see `Package.housed_same`. Two parts never share a cell. -/
def Package.housed (P : Package) : Bool :=
  decide (P.places.map fun p => (p.1,p.2.part)).Nodup && decide (P.places.map fun p => (p.2.entry,p.2.field)).Nodup &&
    P.spec.tables.all fun t => P.placed t || P.computed t

/-- The tables without cells, with the invariant that determines each. -/
def Package.unplaced (P : Package) : List (String × Spec.Invariant) :=
  (P.spec.tables.filter fun t => !P.placed t).filterMap fun t => (P.spec.invariants.find? (P.fixes t)).map (t.name,·)

/-- The tables without cells, with the value that the invariant gives them. -/
def Package.recipes (P : Package) : List (String × Spec.Expr) :=
  P.unplaced.filterMap fun (t,i) => (i.rule.solve t).map (t,·)

end Hence.Core
