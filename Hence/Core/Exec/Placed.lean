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

/-- The key that a part has besides those of its table: the index of a word of a long string. -/
def Piece.extra : Piece → Spec.Ty → List Spec.Ty
  | .long, .text most => [.index ((most+31)/32)]
  | _, _ => []

/-- The bounds of the keys of an entry that is a chain. -/
def _root_.Hence.Core.Storage.Entry.bounds : Storage.Entry → Option (List Nat)
  | .chain first rest => some (first.dims.map (·.count) ++ Storage.limits rest)
  | _ => none

/-- How many words behind the hash the place of a long string has: the bound of the last key of its chain. -/
def Package.behind (P : Package) (p : Place) : Nat :=
  (((P.layout.entries[p.entry]?).bind (·.bounds)).bind (·.getLast?)).getD 0

/-- Every place of a long string lies in a chain with at least one key. -/
def Package.longs (P : Package) : Bool :=
  P.places.all fun (_,p) => p.part != .long || ((P.layout.entries[p.entry]?).bind (·.bounds)).any (!·.isEmpty)

/-- This place belongs to a table of the specification and has the keys of this table, and the words of a long string one
    more. -/
def Package.owns (P : Package) (name : String) (p : Place) : Bool :=
  P.spec.tables.any fun t => t.name == name &&
    (match p.part with | .lane k _ => k < EVM.modulus | _ => true) &&
    (P.layout.entries[p.entry]?).any (·.takes (if p.part.isLane then 0 else t.keys.length + (p.part.extra t.value).length))

/-- The parts that may hold the values of a type together. A string may also live as Solidity keeps it: up to 31 bytes in
    one slot, a longer one with its length there and its words behind the hash of the slot. -/
def Spec.Ty.forms (t : Spec.Ty) : List (List Piece) :=
  t.pieces :: match t with
    | .text most => [if most < 32 then [.head] else [.head,.long]]
    | _ => [[.compact,.spill],[.limbLow,.limbHigh]]

/-- This part of the table has a cell of its own for every key, and the words of a long string for every index. -/
def Package.hosts (P : Package) (t : Spec.Table) (part : Piece) : Bool :=
  P.places.any fun (name,p) => name == t.name && p.part == part &&
    (P.layout.entries[p.entry]?).any (·.hosts (t.keys ++ part.extra t.value) p.field)

/-- The table has a cell of its own, and one that holds strings has a cell of its own for the length and for each word,
    or one slot as Solidity keeps a short string. -/
def Package.placed (P : Package) (t : Spec.Table) : Bool :=
  t.value.forms.any fun parts => parts.all (P.hosts t)

/-- So many bits hold every number below `b`. -/
def bitsBelow (b : Nat) : Nat := (b-1).log2+1

namespace Storage.Lanes

/-- The ordinary type bounds and the bounds for particular keys implied by the invariants. -/
def caps (p : Spec) : List Spec.Cap :=
  (p.tables.filterMap fun t => t.value.bound.map fun b => ⟨t.name,none,b⟩) ++
  p.invariants.flatMap (·.rule.limits (Spec.Caps.valid p))

theorem caps_true {p : Spec} {s : Spec.State} (valid : Spec.Valid p s) :
    ∀ c ∈ caps p, c.True s := by
  intro c hc
  rcases List.mem_append.mp hc with decl | rule
  · obtain ⟨t,ht,eq⟩ := List.mem_filterMap.mp decl
    cases bound : t.value.bound <;> simp [bound] at eq
    subst c
    intro ks _
    simpa [Spec.Ty.has,bound] using valid.1 t ht ks
  · obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp rule
    exact Spec.Rule.limits_true (Spec.Low.valid valid) (valid.2 i hi) c mem

end Storage.Lanes

/-- Each fixed key uses a width justified by the specification, never by the optimizer. -/
def Package.fitsLane (P : Package) (T : String) (k w : Nat) : Bool :=
  0 < w && w ≤ 256 && (Storage.Lanes.caps P.spec).any fun c =>
    c.table == T && c.contains [k] && c.limit ≤ 2^w

/-- How many bits of its word this place takes. The type of a table and the invariants limit its values. A number
without such a limit needs a word of its own. -/
def Package.room (P : Package) (T : String) (p : Place) : Nat := match p.part with
  | .compact => 65
  | .lane k w => if P.fitsLane T k w then w else 256
  | .whole => match P.spec.tables.filter (·.name == T) with
    | [t] => ((t.limit P.spec).map bitsBelow).getD 256
    | _ => 256
  | _ => 256

/-- The width of every place. `Package.room` goes through the invariants each time, so whoever looks at many paths works this
list out once and asks `Package.wide`. -/
def Package.widths (P : Package) : List ((String × Place) × Nat) := P.places.map fun x => (x,P.room x.1 x.2)

/-- The width of a place by such a list. -/
def Package.wide (P : Package) (list : List ((String × Place) × Nat)) (T : String) (p : Place) : Nat :=
  match list.lookup (T,p) with
  | some n => n
  | none => P.room T p

theorem Package.wide_is (P : Package) : P.wide P.widths = P.room := by
  have all (xs : List (String × Place)) (y : String × Place) (n : Nat)
      (h : (xs.map fun x => (x,P.room x.1 x.2)).lookup y = some n) : n = P.room y.1 y.2 := by
    induction xs with
    | nil => cases h
    | cons x xs ih =>
      rw [List.map_cons,List.lookup_cons] at h
      cases e : y == x with
      | true => rw [e] at h; cases eq_of_beq e; exact (Option.some.inj h).symm
      | false => rw [e] at h; exact ih h
  funext T p
  unfold wide
  split
  · next n h => exact all _ _ _ h
  · rfl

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

/-- A lane lives in a fixed word. The width and key must be checked even if it has the word to itself. -/
def Package.fixedLanes (P : Package) : Bool :=
  P.places.all fun (T,p) => match p.part with
    | .lane k w => P.fitsLane T k w && (P.layout.entries[p.entry]?).any fun
      | .scalar slots => p.field < slots.length
      | _ => false
    | _ => true

/-- A sliced table has just one encoding, with no extra or repeated coordinates. Check this
    also when a table could otherwise be admitted as computed, constant or entirely zero. -/
def Package.tabled (P : Package) : Bool :=
  P.fixedLanes && (P.places.all fun (T,p) => match p.part with
    | .lane k _ =>
      (P.spec.tables.any fun t => t.name == T && t.value.pieces == [.whole] &&
        match t.keys with | [.index n] => k < n && n ≤ 64 | _ => false) &&
      (P.places.all fun (U,q) => T != U || q.part.isLane) &&
      (P.places.countP fun (U,q) => T == U && match q.part with | .lane i _ => k == i | _ => false) == 1
    | _ => true) && P.places.all fun (name,p) => P.owns name p

/-- All coordinates are represented, and every neighbour has an independent bound. -/
def Package.laned (P : Package) (t : Spec.Table) : Bool :=
  t.value.pieces == [.whole] && match t.keys with
    | [.index n] => 0 < n && n ≤ 64 && (List.range n).all fun k =>
        P.places.any fun (T,p) => T == t.name && (match p.part with | .lane i _ => i == k | _ => false) &&
          (P.among p.entry p.field).all (·.2.part.isLane)
    | _ => false

theorem Package.lane_cell {P : Package} (fixed : P.fixedLanes = true) {y : String × Place}
    (m : y ∈ P.places) (lane : y.2.part.isLane = true) :
    ∀ ks, P.layout.Valid ⟨y.2.entry,ks,y.2.field⟩ ↔ ks = [] := by
  obtain ⟨T,p⟩ := y
  have ok := List.all_eq_true.mp fixed (T,p) m
  dsimp only at lane ok ⊢
  cases h : p.part <;> rw [h] at lane <;> try contradiction
  rw [h] at ok
  obtain ⟨_,cell⟩ := Bool.and_eq_true _ _ |>.mp ok
  rw [Option.any_eq_true] at cell
  obtain ⟨e,at_,field⟩ := cell
  cases e <;> try contradiction
  intro ks
  constructor
  · rintro ⟨e,at',valid⟩
    dsimp only at at'
    rw [at_] at at'
    cases at'
    exact valid.1
  · rintro rfl
    exact ⟨_,at_,rfl,of_decide_eq_true field⟩

/-- The code holds every entry of the table. A table with more keys than there are holes is not looked at. -/
def Package.oneInCode (P : Package) (t : Spec.Table) : Bool :=
  t.value.pieces == [.whole] && decide ((t.keys.map (·.bound.getD EVM.modulus)).prod ≤ P.holes.length) &&
    (Spec.keyLists t.keys).all fun ks => P.holes.any fun h => h.field == t.name && h.keys == ks && h.part == .whole

/-- A scalar can also be fixed by its two base-2^256 digits. Neither digit
alone determines the field or bounds it by a single word. -/
def Package.graven (P : Package) (t : Spec.Table) : Bool :=
  P.oneInCode t || (t.keys.isEmpty && t.value.pieces == [.whole] &&
    [Piece.limbLow, Piece.limbHigh].all fun part =>
      P.holes.any fun h => h.field == t.name && h.keys == [] && h.part == part)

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

/-- What an invariant `T <= m` or `T < m` says about a table `T` without keys: its value is at most this number. The code of
    solc's IR pipeline keeps the length of a list below `2^64` like this, whatever the type of the length. -/
def Spec.Rule.below (T : String) : Spec.Rule → Option Nat
  | .holds (.op .le (.read T' []) (.lit m)) => if T' = T then some m else none
  | .holds (.op .lt (.read T' []) (.lit m)) => if T' = T then some (m - 1) else none
  | _ => none

/-- What an invariant `T <= m` or `T < m` says about the value of `T`. -/
theorem Spec.Rule.below_le {T : String} {r : Spec.Rule} {m : Nat} (h : r.below T = some m) {s : Spec.State}
    (holds : r.Holds s) : s T [] ≤ m := by
  unfold Spec.Rule.below at h
  split at h
  all_goals first
    | (split at h
       · next same =>
         cases h; subst same
         simp only [Spec.Rule.Holds,Spec.Expr.True,Spec.Expr.eval,Spec.evalAll,Spec.Op.apply,bind,Option.bind,pure] at holds
         split at holds <;> simp_all <;> omega
       · cases h)
    | cases h

/-- A number that no value of this expression exceeds in a typed state where `rules` hold: a number itself, or for a table
    without keys, as the length of a list is, the bound that an invariant gives or else the bound of its type. -/
def Spec.Expr.cap (tables : List Spec.Table) (rules : List Spec.Rule) : Spec.Expr → Option Nat
  | .lit m => some m
  | .read T [] => (rules.findSome? (·.below T)).or
      ((tables.find? fun u => u.name == T && u.keys.isEmpty).bind (·.value.bound))
  | _ => none

/-- An invariant `each r: T, r < m || r.f == 0` about a table of one key, with the key types of the table, where `m` is a
    number or a table without keys that a type or an invariant bounds: it is zero from the bound on. -/
def Spec.Rule.zeroFrom (t : String) (keys : List Spec.Ty) (tables : List Spec.Table) (rules : List Spec.Rule) :
    Spec.Rule → Option Nat
  | .every tys (.ite (.op .lt (.var 0) e) (.lit 1) (.op .eq (.read t' [.var 0]) (.lit 0))) =>
    if t' = t ∧ tys = keys ∧ tys.length = 1 then e.cap tables rules else none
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
  decide (t.value.pieces = [.whole]) && P.spec.invariants.any fun i => (i.rule.zeroFrom t.name t.keys P.spec.tables (P.spec.invariants.map (·.rule))).any fun m =>
    P.places.any fun (name,p) => name == t.name && p.part == .whole && (P.layout.entries[p.entry]?).any (·.room m p.field)

/-- Every table has cells, stands in the code, follows from others by an invariant, or has cells below a key from which an
invariant makes it zero. A table with none of these would be missing in what
`Stands` and `Valid` say together, see `Package.housed_same`. Two parts never share a bit, every part ends within its
word, and nothing else has a cell. Every method keeps the keys of its writes within their types, see `Spec.Keyed`. -/
def Package.housed (P : Package) : Bool :=
  decide (P.places.map fun p => (p.1,p.2.part)).Nodup &&
    (decide (P.places.Pairwise (P.apart · ·)) && P.places.all fun (T,p) => p.shift + P.room T p ≤ 256) &&
    (P.spec.keyed && P.tabled && P.engraved &&
      P.spec.tables.all fun t => P.placed t || P.graven t || P.computed t || P.capped t || (P.fixedLanes && P.laned t))

theorem Package.housed_keyed {P : Package} (ok : P.housed = true) : P.spec.keyed = true := by
  simp only [Package.housed,Bool.and_eq_true] at ok
  exact ok.2.1.1.1

theorem Package.housed_owns {P : Package} (ok : P.housed = true) {T : String} {p : Place} (here : (T,p) ∈ P.places) :
    P.owns T p = true := by
  simp only [Package.housed,Package.tabled,Bool.and_eq_true] at ok
  exact List.all_eq_true.mp ok.2.1.1.2.2 _ here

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

/-- The last of the keys of a cell is below the last bound. -/
theorem below_last : ∀ {ks ns : List Nat}, Storage.Below ks ns → ns ≠ [] →
    ks = ks.dropLast ++ [ks.getLast?.getD 0] ∧ ks.getLast?.getD 0 < ns.getLast?.getD 0
  | [], [], _, h => absurd rfl h
  | [_], [_], h, _ => ⟨rfl,by simpa [Storage.Below] using h⟩
  | k :: k' :: ks, n :: n' :: ns, h, _ => by
    obtain ⟨_,rest⟩ := h
    obtain ⟨e,lt⟩ := below_last (ks := k' :: ks) (ns := n' :: ns) rest (List.cons_ne_nil _ _)
    refine ⟨?_,by simpa only [List.getLast?_cons_cons] using lt⟩
    rw [List.dropLast_cons_cons,List.getLast?_cons_cons,List.cons_append,← e]
  | [_], _ :: _ :: _, h, _ => by simp [Storage.Below] at h
  | _ :: _ :: _, [_], h, _ => by simp [Storage.Below] at h
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

/-- A cell of the place of a long string has the keys of the entry and the index of a word below the bound of the place. -/
theorem Package.long_cell {P : Package} (longs : P.longs = true) {y : String × Place} (m : y ∈ P.places)
    (long : y.2.part = .long) {ks : List Nat} (valid : P.layout.Valid ⟨y.2.entry,ks,y.2.field⟩) :
    ks = ks.dropLast ++ [ks.getLast?.getD 0] ∧ ks.getLast?.getD 0 < P.behind y.2 := by
  have one := List.all_eq_true.mp longs y m
  obtain ⟨name,p⟩ := y
  dsimp only at one long valid ⊢
  rw [long] at one
  obtain ⟨e,at_,admits⟩ := valid
  dsimp only at at_ admits
  unfold Package.behind
  rw [at_] at one ⊢
  cases e with
  | chain first rest =>
    simp only [Option.bind_some,Storage.Entry.bounds,Option.any_some,bne_self_eq_false,Bool.false_or,Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at one
    exact below_last admits.1 one
  | _ => simp [Storage.Entry.bounds] at one

end Hence.Core
