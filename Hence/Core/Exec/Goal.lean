import Hence.Core.Exec.Lower
import Hence.Core.Exec.Heard
import Hence.Core.Exec.Parts
import Hence.Core.Exec.Bits

/-! The conditions left for the prover. They speak about calldata words, table
reads and the flow of one method. Slots, hashes and memory are gone. -/
namespace Hence.Core
open EVM World World.Execution

/-- Decidable sanity of the untrusted layout data. -/
def Package.sane (P : Package) : Bool :=
  P.layout.check && P.housed && Abi.static P.spec

namespace Exec

structure Read where
  term : W
  table : String
  keys : List W
  /-- The call after which the tables are read, or zero for those at entry. -/
  epoch : Nat := 0
  part : Piece := .whole
  /-- The value takes so many bits of its word. -/
  bits : Nat := 256
  deriving Repr, DecidableEq

structure Row where
  table : String
  keys : List W
  value : W
  part : Piece := .whole
  deriving Repr, DecidableEq

/-- `same` rewrites a comparison of two slots into one of their keys. `fields` rewrites what the code makes of a loaded
word with several values: the second term names those values only. -/
structure Lowered where
  reads : List Read
  same : List (W × W)
  fields : List (W × W) := []
  writes : List Row
  /-- The tables of single words. -/
  words : List String
  /-- The calls after which the tables made sense. -/
  epochs : List Nat := []
  deriving Repr, DecidableEq

def W.hashes : W → Bool
  | .hash _ => true
  | .un _ a => a.hashes
  | .bin _ a b => a.hashes || b.hashes
  | _ => false

/-- A word above all addresses that is put together from a number and another word, such as the slot of a field. -/
def W.tagged : W → Bool
  | .bin .or (.lit b) _ | .bin .or _ (.lit b) | .bin .add (.lit b) _ | .bin .add _ (.lit b) => 2^160 ≤ b % modulus
  | _ => false

/-- Storage reads, words that the constructor filled in and slot comparisons inside a term. -/
def W.parts : W → List W
  | .un _ a => a.parts
  | .bin .eq a b =>
    (if a.hashes || b.hashes || a.tagged || b.tagged then [.bin .eq a b] else []) ++ a.parts ++ b.parts
  | .bin _ a b | .cons a b => a.parts ++ b.parts
  | .addmod a b m | .mulmod a b m | .ite a b m => a.parts ++ b.parts ++ m.parts
  | .fetch .code a => .fetch .code a :: a.parts
  | .fetch _ a => a.parts
  | .sel e k => .sel e k :: k.parts
  | .tsel _ k | .hash k | .codeSize _ k => k.parts
  | .word .code o => [.word .code o]
  | _ => []

def Mem.terms (m : Mem) : List W := m.filterMap fun c => match c.src with | .word w => some w | _ => none

def Out.terms : Out → List W
  | .parts m => m.terms
  | .whole _ => []

def SLog.terms (g : SLog) : List W := g.topics ++ Mem.terms g.data

/-- The words of a call: whom it asks, what it sends, and what was logged before it. -/
def Sent.terms (x : Sent) : List W := x.target :: x.value :: Mem.terms x.data ++ x.logs.flatMap SLog.terms

def Leaf.terms (l : Leaf) : List W :=
  l.state.path.flatMap (fun | .test w _ => [w] | .name _ w => [w] | .law _ ws => ws | _ => []) ++
  l.state.writes.flatMap (fun (k,v) => [k,v]) ++
  l.state.logs.flatMap SLog.terms ++ l.state.sent.flatMap Sent.terms ++ l.data.terms ++
  match l.owed with
  | some (.start _ now) => now
  | some (.round _ now before _) => now ++ before
  | some (.bounds _ _ args) => args
  | some .window | none => []

def keysEqual : List W → List W → W
  | [], [] => .lit 1
  | [a], [b] => .bin .eq a b
  | a :: as, b :: bs => .bin .and (.bin .eq a b) (keysEqual as bs)
  | _, _ => .lit 0

/-- The value of a place, cut out of its word. -/
def W.field (w : W) (s n : Nat) : W := .bin .and (if s = 0 then w else .bin .shr (.lit s) w) (.lit (ones n))

/-- The values in a word, by terms. A value that begins at bit zero and is alone is the word itself. -/
def valuesOf (R : String → Place → Nat) (xs : List (String × Place)) (w : W) : List ((String × Place) × W) :=
  match xs with
  | [x] => if x.2.shift = 0 then [(x,w)] else [(x,w.field x.2.shift (R x.1 x.2))]
  | xs => xs.map fun x => (x,w.field x.2.shift (R x.1 x.2))

/-- The same as slices of the word, if every value has a bound. -/
def slicesOf (R : String → Place → Nat) (xs : List (String × Place)) (w : W) : Option Slices :=
  if xs.all fun x => R x.1 x.2 < 256 then
    some ((valuesOf R xs w).map fun (x,v) => (x.2.shift,R x.1 x.2,v)) else none

/-- The words from the storage and the names that a term is made of. The keys of such a word do not count. -/
def W.sources : W → List W
  | .sel e k => [.sel e k]
  | .var i => [.var i]
  | .un _ a | .fetch _ a | .hash a => a.sources
  | .bin _ a b | .cons a b => a.sources ++ b.sources
  | .addmod a b m | .mulmod a b m | .ite a b m => a.sources ++ b.sources ++ m.sources
  | _ => []

/-- What is zero if a word is zero that joins several tests. A long test has a name, and the parts lie behind it. -/
def W.zeros (path : List Fact) : Nat → W → List W
  | 0, _ => []
  | n+1, .bin .or a b => a :: b :: (W.zeros path n a ++ W.zeros path n b)
  | n+1, .var i => match named path i with
    | some v => v :: W.zeros path n v
    | none => []
  | _, _ => []

/-- The single tests behind the joined ones that the path has passed. -/
def disjoined (path : List Fact) : List Fact := path.flatMap fun
  | .test w false => (w.zeros path 16).map fun v => .test v false
  | _ => []

/-- The equations of a law. -/
def Law.equations : Law → List (Num × Num)
  | .rel .eq a b => [(a,b)]
  | .and a b => a.equations ++ b.equations
  | _ => []

/-- The words between which a number is a choice. -/
def Num.choices (args : List W) : Num → Option (List W)
  | .arg i => args[i]?.map ([·])
  | .lit k => if k < modulus then some [.lit k] else none
  | .test _ _ _ x y => match x.choices args, y.choices args with
    | some a, some b => some (a ++ b)
    | _, _ => none
  | _ => none

/-- Where two branches of the code meet, a law says which words a name can stand for. -/
def origins (path : List Fact) (i : Nat) : List (List W) := path.flatMap fun
  | .law l args => l.equations.filterMap fun e => if e.1.choices args = some [.var i] then e.2.choices args else none
  | _ => []

/-- A bound that all these words keep. -/
def topOf (path : List Fact) (ws : List W) : Nat := ws.foldr (fun w n => max (w.top path) n) 0

/-- The bound that the type of a table gives for its entries, if a word can break it. -/
def _root_.Hence.Core.Package.limit (P : Package) (t : String) : Option Nat :=
  ((P.spec.tables.find? (·.name = t)).bind (·.value.bound)).filter fun b => 0 < b ∧ b < modulus

/-- The bound that an invariant `t <= m` or `t < m` gives for a table without keys, as the length of a list has in the code of
solc's IR pipeline. -/
def _root_.Hence.Core.Package.below (P : Package) (t : String) : Option Nat :=
  ((P.spec.invariants.findSome? (·.rule.below t)).map (· + 1)).filter fun b => b < modulus

/-- The bound for an entry of `t`: for a table without keys that of an invariant, as `Spec.Expr.cap` takes it, else that of
its type. -/
def _root_.Hence.Core.Package.limitAt (P : Package) (t : String) (keyless : Bool) : Option Nat :=
  (if keyless then P.below t else none).or (P.limit t)

/-- The values at these places take so many bits of their word, counted from the lowest. -/
def reachOf (R : String → Place → Nat) (xs : List (String × Place)) : Nat :=
  xs.foldr (fun x n => max (x.2.shift + R x.1 x.2) n) 0

section
variable (P : Package) (R : String → Place → Nat) (l : Leaf)

/-- What the types of the tables say about the words from the storage that a term is made of. The tables make
sense at entry and after the calls `es`. A key of a table can be such a word, and so can the key of its entry. -/
def Leaf.sized (es : List Nat) : Nat → W → List Fact
  | 0, _ => []
  | n+1, w => w.sources.flatMap fun
    | .var i => match named l.state.path i with
      | some v => Leaf.sized es n v
      | none => (origins l.state.path i).flatMap fun ws =>
        let m := topOf (ws.flatMap (Leaf.sized es n) ++ l.state.path) ws
        if m+1 < modulus then [.test (.bin .lt (.var i) (.lit (m+1))) true] else []
    | .sel e k => if e ∈ es then
        match (spotOf P.layout (Leaf.sized es n k ++ l.state.path) l.state.asks k).map fun c =>
            (P.among c.entry c.field,c.keys.isEmpty) with
        | some ([(t,⟨_,_,.whole,0⟩)],keyless) => match P.limitAt t keyless with
          | some b => [.test (.bin .lt (.sel e k) (.lit b)) true]
          | none => []
        -- The code does not cut off what stands above the highest value.
        | some (xs,_) => if reachOf R xs < 256 then [.test (.bin .lt (.sel e k) (.lit (2^reachOf R xs))) true] else []
        | none => []
      else []
    | _ => []

/-- The cell of a slot. The names in the path and the types of the tables are only asked if the path does not say
enough about the keys. -/
def Leaf.cell (es : List Nat) (k : W) : Option Spot :=
  match spotOf P.layout l.state.path l.state.asks k with
  | some c => some c
  | none => spotOf P.layout (l.sized P R es 4 k ++ (disjoined l.state.path ++ l.state.path)) l.state.asks k

/-- A slot that some table has. -/
def Leaf.spot (es : List Nat) (k : W) : Option (Spot × List (String × Place)) := do
  let c ← l.cell P R es k
  let xs := P.among c.entry c.field
  if xs.isEmpty then none else return (c,xs)

/-- The values in a loaded word, each with its table. -/
def Leaf.read (es : List Nat) (t : W) : Except String (List Read) :=
  match t with
  | .sel e k =>
    if e ≠ 0 ∧ e ∉ l.epochs then .error s!"pc {l.state.pc}: a loop or a library needs storage after a call that left methods open" else
    match l.spot P R es k with
    | some (c,xs) => .ok ((valuesOf R xs t).map fun (x,v) => ⟨v,x.1,c.keys,e,x.2.part,R x.1 x.2⟩)
    | none => .error s!"pc {l.state.pc}: read outside the layout"
  | _ => .ok []

def Leaf.compare (es : List Nat) (t : W) : Option (W × W) :=
  match t with
  | .bin .eq a b => do
    let (c,_) ← l.spot P R es a
    let (d,_) ← l.spot P R es b
    return (t,if c.entry = d.entry ∧ c.field = d.field then keysEqual c.keys d.keys else .lit 0)
  | _ => none

/-- What a loaded word consists of, if the layout says it. -/
def Leaf.slices (es : List Nat) : W → Option Slices
  | .sel e k => if e ∈ es then (l.spot P R es k).bind fun (_,xs) => slicesOf R xs (.sel e k) else none
  | _ => none

/-- Masks and shifts lead from here to a loaded word whose values are known, or to one of the names `led` that do. These
are the operations that `W.slice` takes apart. Any other one computes with a value, such as `total / t * 3` in a long
division: its names have to stay, since the rules for such sequences follow them. -/
def W.masks (cells : W → Option Slices) (led : List Nat) : W → Bool
  | .bin .or a b => a.masks cells led || b.masks cells led
  | .bin .and a (.lit _) | .bin .and (.lit _) a | .bin .shl (.lit _) a | .bin .shr (.lit _) a => a.masks cells led
  | .bin .mul (.lit m) a | .bin .mul a (.lit m) | .bin .div a (.lit m) => (power? (m % modulus)).isSome && a.masks cells led
  | .ite _ a b => a.masks cells led || b.masks cells led
  | .var i => led.contains i
  | .sel e k => (cells (.sel e k)).isSome
  | _ => false

/-- A loaded word that holds more than one value, or one that does not begin at bit zero. Nothing is cut out of others. -/
def shared (cells : W → Option Slices) (w : W) : Option Slices :=
  match cells w with
  | some [(s,n,v)] => if v = w then none else some [(s,n,v)]
  | l => l

/-- The names from which masks and shifts lead to a shared word. A path has its newest fact first. The name of a word with
a single value stays, as an equation for it would only say what the path says already. -/
def Leaf.led (cells : W → Option Slices) : List Nat :=
  l.state.path.foldr (fun f led => match f with
    | .name i w => if w.masks (shared cells) led then i :: led else led
    | _ => led) []

/-- A value that was cut or moved to its place in a word, or several of them joined. -/
def W.moved (led : List Nat) : W → Bool
  | .bin .shl (.lit _) _ | .bin .and (.lit _) _ | .bin .and _ (.lit _) => true
  | .bin .mul (.lit m) _ | .bin .mul _ (.lit m) => (power? (m % modulus)).isSome
  | .bin .or a b => a.moved led || b.moved led
  | .var i => led.contains i
  | _ => false

/-- The names that matter for a write: those that lead to a loaded word, and those of values on the way into the new one. -/
def Leaf.placing (cells : W → Option Slices) : List Nat :=
  l.state.path.foldr (fun f led => match f with
    | .name i w => if w.masks cells led || w.moved led then i :: led else led
    | _ => led) []

/-- The words that shifts and disjunctions join to one word, each with the bit where it begins. -/
def W.pieces (led : List Nat) (path : List Fact) : Nat → W → List (Nat × W)
  | 0, w => [(0,w)]
  | n+1, w => match w with
    | .bin .or a b => W.pieces led path n a ++ W.pieces led path n b
    -- a mask that clears the fields below or beside a value leaves the value as it is
    | .bin .and (.lit m) a => (W.pieces led path n a).map fun (s,v) =>
      (s,if (m % modulus) >>> s = ones (256-s) then v else .bin .and (.lit ((m % modulus) >>> s)) v)
    | .bin .and a (.lit m) => (W.pieces led path n a).map fun (s,v) =>
      (s,if (m % modulus) >>> s = ones (256-s) then v else .bin .and v (.lit ((m % modulus) >>> s)))
    | .bin .shl (.lit m) a => (W.pieces led path n a).map fun (s,v) => (m % modulus + s,v)
    | .bin .mul (.lit m) a | .bin .mul a (.lit m) => match power? (m % modulus) with
      | some m => (W.pieces led path n a).map fun (s,v) => (m + s,v)
      | none => [(0,w)]
    | .var i => match through led path i with
      | some v => W.pieces led path n v
      | none => [(0,w)]
    | w => [(0,w)]

def W.isLit : W → Bool
  | .lit _ => true
  | _ => false

/-- The least number of bits that the list gives for a word. -/
def thinnest (l : List (W × Nat)) (w : W) : Option Nat :=
  l.foldr (fun y r => if y.1 = w then some (match r with | some n => min y.2 n | none => y.2) else r) none

/-- The values that a write of `v` leaves in the word `c`, each with its table. All other bits have to be zero.

The code need not show that a value fits its place, since the invariants limit it after the call. Such a value is written
down as it is, and `rows_hold` proves that it fits: it is an entry of the tables at the end, and these make sense. -/
def Leaf.divide (cells : W → Option Slices) (v : W) (c : Spot) (xs : List (String × Place)) : Except String (List Row) :=
  let led := l.placing cells
  let mask := Slices.mask (xs.map fun x => (x.2.shift,R x.1 x.2,.lit 0))
  let rows (cells : W → Option Slices) : List Row :=
    xs.map fun x => ⟨x.1,c.keys,v.slice cells led l.state.path 64 x.2.shift (R x.1 x.2),x.2.part⟩
  if v.bits cells led l.state.path 64 ||| mask = mask then .ok (rows cells) else
  -- the bits of a number are known, wherever it begins
  let loose := (v.pieces led l.state.path 64).flatMap fun (s,a) =>
    if a.masks cells led || a.isLit then [] else
      (xs.filter fun x => x.2.shift = s ∧ R x.1 x.2 < 256 ∧ ¬ a.bits cells led l.state.path 64 < 2^R x.1 x.2).map (a,·)
  let more (w : W) := match thinnest (loose.map fun y => (y.1,R y.2.1 y.2.2)) w with
    | some n => some [(0,n,w)]
    | none => cells w
  if v.bits more led l.state.path 64 ||| mask = mask ∧ ∀ y ∈ loose, ⟨y.2.1,c.keys,y.1,y.2.2.part⟩ ∈ rows more then .ok (rows more)
  else .error s!"pc {l.state.pc}: write to bits that no table has"

def Leaf.row (es : List Nat) (cells : W → Option Slices) : W × W → Except String (List Row)
  | (k,v) => match l.spot P R es k with
    | some (c,[x]) => if x.2.shift = 0 then .ok [⟨x.1,c.keys,v,x.2.part⟩] else l.divide R cells v c [x]
    | some (c,xs) => l.divide R cells v c xs
    | none => .error s!"pc {l.state.pc}: write outside the layout"

/-- The tables that live in a slot of their own. -/
def _root_.Hence.Core.Package.words : List String :=
  P.places.filterMap fun (t,p) => match P.layout.entries[p.entry]? with
    | some (.scalar slots) =>
      if p.field < slots.length ∧ P.among p.entry p.field = [(t,p)] ∧ p.part = .whole ∧ p.shift = 0 then some t else none
    | _ => none

/-- The single values that fit a word, because one in the storage or in the code holds them. -/
def _root_.Hence.Core.Package.lone : List String :=
  P.words ++ (P.holes.filterMap fun h => if h.keys = [] ∧ h.part = .whole ∧ h.bytes ≤ 32 then some h.field else none).eraseDups

/-- All terms of this kind inside of a term. -/
def W.masking (cells : W → Option Slices) (led : List Nat) : W → List W
  | .un op a => a.masking cells led
  | .bin o a b => (if (W.bin o a b).masks cells led then [.bin o a b] else []) ++ a.masking cells led ++ b.masking cells led
  | .cons a b => a.masking cells led ++ b.masking cells led
  | .addmod a b m => a.masking cells led ++ b.masking cells led ++ m.masking cells led
  | .mulmod a b m => a.masking cells led ++ b.masking cells led ++ m.masking cells led
  | .ite c a b => (if (W.ite c a b).masks cells led then [.ite c a b] else []) ++ c.masking cells led ++ a.masking cells led ++ b.masking cells led
  | .fetch _ a | .tsel _ a | .hash a | .codeSize _ a => a.masking cells led
  | .sel e k => (if (W.sel e k).masks cells led then [.sel e k] else []) ++ k.masking cells led
  | _ => []

/-- Looks the loaded words up that a leaf mentions. -/
def Leaf.known (es : List Nat) (parts : List W) : W → Option Slices :=
  let list := parts.filterMap fun w => (l.slices P R es w).map (w,·)
  fun w => if list.isEmpty then none else match w with
    | .sel e k => list.lookup (.sel e k)
    | _ => none

/-- The masks and shifts that the values of the loaded words make superfluous. -/
def Leaf.fields (cells : W → Option Slices) : List (W × W) :=
  let led := l.led cells
  (l.terms.flatMap (W.masking cells led)).eraseDups.filterMap fun w =>
    let v := w.slice cells led l.state.path 64 0 256
    if v = w then none else some (w,v)

/-- The table and the key of a word at `w` in the code, if each place that the path allows holds the entry with its number. -/
def _root_.Hence.Core.Package.series (path : List Fact) (w : W) : Option (Hole × W) :=
  match w.rowed path with
  | some (a,m,x) => match x.span path with
    | some (o,ks) => match P.holes.find? (·.start = a+m*o) with
      | some h => if h.part != .long && ks.all fun k => decide (a+m*(o+k) < modulus) && P.holes.any fun g =>
          g.start = a+m*(o+k) ∧ g.bytes = 32 ∧ g.field = h.field ∧ g.part = h.part ∧ g.keys = [o+k] then some (h,x) else none
      | none => none
    | none => none
  | none => none

/-- The same for a leaf. The types of the tables are only asked if the path does not say enough about the key, see `Leaf.cell`. -/
def Leaf.series (es : List Nat) (w : W) : Option (Hole × W) :=
  match P.series l.state.path w with
  | some x => some x
  | none => P.series (l.sized P R es 4 w ++ (disjoined l.state.path ++ l.state.path)) w

/-- The bytes of the code that hold an entry of a table. The entry has the same value after every call. The words of a long
string are no field of the code. -/
def Leaf.etched (es : List Nat) (parts : List W) : List Read :=
  parts.flatMap fun
    | .word .code o => (P.holes.filter fun h => h.start = o ∧ h.bytes ≤ 32 ∧ (∀ k ∈ h.keys, k < modulus) ∧ h.part ≠ .long).flatMap fun h =>
      es.map fun e => ⟨W.cut (.word .code o) 0 h.bytes,h.field,h.keys.map .lit,e,h.part,256⟩
    | .fetch .code w => match l.series P R es w with
      | some (h,x) => es.map fun e => ⟨.fetch .code w,h.field,[x],e,h.part,256⟩
      | none => []
    | _ => []

/-- The loaded words in the calls of a leaf. A word from the code has no name on the path, so only its call shows it. -/
def Leaf.told : List W := (l.state.sent.flatMap fun x => x.target :: x.value :: Mem.terms x.data).flatMap W.parts

/-- With `first` the code is an initcode. Its words say nothing about the fields. The reads of the code come first, because a
key of the others can be such a word. -/
def Leaf.lower (first : Bool := false) : Except String Lowered := do
  let parts := (l.terms.flatMap W.parts).eraseDups
  let es := 0 :: l.epochs
  let cells := l.known P R es parts
  let reads ← parts.mapM (l.read P R es)
  let writes ← l.state.writes.mapM (l.row P R es cells)
  if l.state.epoch ≠ 0 ∧ l.state.epoch ∉ l.epochs ∧ l.loops = false then
    throw s!"pc {l.state.pc}: the tables at the end are unknown"
  return ⟨(if first then [] else l.etched P R es (parts ++ l.told).eraseDups) ++ reads.flatten,parts.filterMap (l.compare P R es),l.fields cells,writes.flatten,if first then P.words else P.lone,l.epochs⟩
end

variable [H : Hash] {σ : Val} {P : Package} {l : Leaf} {s : Spec.State}

/-- The tables after the writes of a leaf, latest first. This is for tables whose values fit one word. -/
def post (σ : Val) (rows : List Row) (s : Spec.State) : Spec.State :=
  rows.foldr (fun r s t ks => if t = r.table ∧ ks = r.keys.map (W.den σ) then r.value.den σ else s t ks) s

/-- The words after the writes of a leaf, latest first. -/
def written (σ : Val) (rows : List Row) (w : Words) : Words :=
  rows.foldr (fun r w t p ks => if (t = r.table ∧ p = r.part) ∧ ks = r.keys.map (W.den σ) then r.value.den σ else w t p ks) w

/-- The parts of the tables that the storage or the code shows. -/
def _root_.Hence.Core.Package.parts (P : Package) : List (String × Piece) :=
  P.places.map (fun x => (x.1,x.2.part)) ++ P.holes.map fun h => (h.field,h.part)

theorem _root_.Hence.Core.Package.parts_place {P : Package} {x : String × Place} (m : x ∈ P.places) : (x.1,x.2.part) ∈ P.parts :=
  List.mem_append_left _ (List.mem_map_of_mem m)

theorem _root_.Hence.Core.Package.parts_hole {P : Package} {h : Hole} (m : h ∈ P.holes) : (h.field,h.part) ∈ P.parts :=
  List.mem_append_right _ (List.mem_map_of_mem m)

/-- This part of a table with these keys is a cell of the layout, or it stands in the code. -/
def _root_.Hence.Core.Package.Sees (P : Package) (x : String × Piece) (ks : List Nat) : Prop :=
  (∃ y ∈ P.places, y.1 = x.1 ∧ y.2.part = x.2 ∧ P.layout.Valid ⟨y.2.entry,ks,y.2.field⟩) ∨
    ∃ h ∈ P.holes, h.field = x.1 ∧ h.part = x.2

/-- The writes of a leaf turn the tables `s` into `t`, as far as storage and code show them. -/
def Wrote (P : Package) (σ : Val) (rows : List Row) (s t : Spec.State) : Prop :=
  ∀ x ∈ P.parts, ∀ ks, P.Sees x ks → spread t x.1 x.2 ks = written σ rows (spread s) x.1 x.2 ks

/-- The same for the storage alone. -/
def Held (P : Package) (σ : Val) (rows : List Row) (s t : Spec.State) : Prop :=
  ∀ x ∈ P.places, ∀ ks, P.layout.Valid ⟨x.2.entry,ks,x.2.field⟩ →
    spread t x.1 x.2.part ks = written σ rows (spread s) x.1 x.2.part ks

theorem Wrote.kept {rows : List Row} {t : Spec.State} (h : Wrote P σ rows s t) : Held P σ rows s t :=
  fun x m ks valid => h _ (P.parts_place m) ks (.inl ⟨x,m,rfl,rfl,valid⟩)

theorem Held.holds {rows : List Row} {t : Spec.State} (h : Held P σ rows s t) {c : Storage.Cell}
    (valid : P.layout.Valid c) : P.hold (written σ rows (spread s)) c = P.cells t c := by
  rw [← hold_spread]
  refine or_congr fun x m => ?_
  obtain ⟨mem,e,f⟩ := Package.among_iff.mp m
  obtain ⟨entry,keys,field⟩ := c
  dsimp only at e f
  exact congrArg (· <<< x.2.shift) (h x mem _ (by rw [e,f]; exact valid)).symm

theorem Wrote.holds {rows : List Row} {t : Spec.State} (h : Wrote P σ rows s t) {c : Storage.Cell}
    (valid : P.layout.Valid c) : P.hold (written σ rows (spread s)) c = P.cells t c :=
  h.kept.holds valid

/-- Storage that holds one state of the cells holds every other that agrees in the cells of the layout. -/
theorem _root_.Hence.Core.Storage.Represents.congr {L : Storage.Layout} {asked : List EVM.Bytes} {phys : Nat → Nat}
    {a b : Storage.Cell → Nat} {left : Nat → Nat} (rep : Storage.Represents L asked phys a left)
    (h : ∀ c, L.Valid c → a c = b c) : Storage.Represents L asked phys b left :=
  ⟨fun v k => (rep.read v k).trans (h _ v),fun v k => (h _ v).symm.trans (rep.fresh v k),rep.rest⟩

/-- No table holds strings. -/
def plain (P : Package) (rows : List Row) : Bool :=
  rows.all (·.part = .whole) && P.parts.all (·.2 = .whole)

/-- Without strings the final tables are known as a whole. -/
theorem wrote_plain {rows : List Row} (h : plain P rows = true) : Wrote P σ rows s (post σ rows s) := by
  simp only [plain,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨whole,single⟩ := h
  intro x m ks _
  rw [single x m]
  change post σ rows s x.1 ks = _
  clear m
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    change (if x.1 = r.table ∧ ks = r.keys.map (W.den σ) then r.value.den σ else post σ rows s x.1 ks) =
      if (x.1 = r.table ∧ Piece.whole = r.part) ∧ ks = r.keys.map (W.den σ) then r.value.den σ
        else written σ rows (spread s) x.1 .whole ks
    rw [ih fun r m => whole r (List.mem_cons_of_mem _ m),whole r List.mem_cons_self]
    by_cases a : x.1 = r.table ∧ ks = r.keys.map (W.den σ)
    · rw [ite_eq_left a,ite_eq_left ⟨⟨a.1,rfl⟩,a.2⟩]
    · rw [ite_eq_right a,ite_eq_right fun b => a ⟨b.1.1,b.2⟩]

/-- Storage at entry, or after call `e`, represents these tables. -/
def Stored (P : Package) (σ : Val) (s : Spec.State) (e : Nat) : Prop :=
  Storage.Represents P.layout σ.asked (σ.store e) (P.cells (σ.tables s e)) σ.left

/-- Every entry is below the bound that its type gives, a table without keys also below the bound of an invariant, and every
entry fits the bits of its place if its keys are words. -/
structure Sized (P : Package) (s : Spec.State) : Prop where
  limit : ∀ t b, P.limit t = some b → ∀ ks, s t ks < b
  below : ∀ t b, P.below t = some b → s t [] < b
  fits : ∀ t p, P.room t p < 256 → ∀ ks, (∀ k ∈ ks, k < modulus) → spread s t p.part ks < 2^P.room t p

omit H in
theorem Sized.of_proper (h : Spec.Proper P.spec s) : Sized P s := by
  refine ⟨fun t b e ks => ?_,fun t b e => ?_,fun t p narrow ks small => ?_⟩
  rotate_left
  · simp only [Package.below,Option.filter_eq_some_iff,Option.map_eq_some_iff] at e
    obtain ⟨⟨m,found,rfl⟩,_⟩ := e
    obtain ⟨i,mem,is⟩ := List.exists_of_findSome?_eq_some found
    exact Nat.lt_succ_of_le (Spec.Rule.below_le is (h.1.2 i mem))
  · rw [spread_of _ _ (by intro e; simp [Package.room,e] at narrow)]
    exact P.room_proper h narrow small
  simp only [Package.limit,Option.filter_eq_some_iff,Option.bind_eq_some_iff] at e
  obtain ⟨⟨u,find,bound⟩,_⟩ := e
  have name : u.name = t := by simpa using List.find?_some find
  have := h.1.1 u (List.mem_of_find?_eq_some find) ks
  rw [name,Spec.Ty.has,bound] at this
  exact of_decide_eq_true this

omit H in
theorem Sized.empty : Sized P Spec.State.empty := by
  refine ⟨fun t b e ks => ?_,fun t b e => ?_,fun t p _ ks _ => by
    change p.part.at ks 0 < _; rw [Piece.at_zero]; exact Nat.two_pow_pos _⟩
  · simp only [Package.limit,Option.filter_eq_some_iff,decide_eq_true_eq] at e
    exact e.2.1
  · simp only [Package.below,Option.filter_eq_some_iff,Option.map_eq_some_iff] at e
    obtain ⟨⟨m,-,rfl⟩,_⟩ := e
    exact Nat.succ_pos m

omit H in
theorem Spot.small [Hash] (wf : σ.WF) (c : Spot) : ∀ k ∈ (c.cell σ).keys, k < modulus := fun k m => by
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp m
  exact W.den_lt wf w

/-- At entry and after the calls `es` the storage represents tables that hold values of their types. -/
def Grounded (P : Package) (σ : Val) (s : Spec.State) (es : List Nat) : Prop :=
  ∀ e ∈ es, Stored P σ s e ∧ Sized P (σ.tables s e)

theorem holds_append {as bs : List Fact} (a : ∀ f ∈ as, f.holds σ) (b : ∀ f ∈ bs, f.holds σ) :
    ∀ f ∈ as ++ bs, f.holds σ := fun f m => (List.mem_append.mp m).elim (a f) (b f)

theorem W.zeros_den {path : List Fact} (h : ∀ f ∈ path, f.holds σ) (n : Nat) :
    ∀ w : W, w.den σ = 0 → ∀ v ∈ w.zeros path n, v.den σ = 0 := by
  induction n with
  | zero => intro w _ v m; cases m
  | succ n ih =>
    intro w z v m
    unfold W.zeros at m
    split at m
    · cases m
    · next a b e =>
      cases e
      simp only [W.den,Bin.eval,Nat.or_eq_zero_iff] at z
      simp only [List.mem_cons,List.mem_append] at m
      rcases m with rfl | rfl | m | m
      · exact z.1
      · exact z.2
      · exact ih _ z.1 v m
      · exact ih _ z.2 v m
    · next i e =>
      cases e
      split at m
      · next u at_ =>
        have z : u.den σ = 0 := (named_den h at_).symm.trans z
        rcases List.mem_cons.mp m with rfl | m
        · exact z
        · exact ih _ z v m
      · cases m
    · cases m

theorem disjoined_holds {path : List Fact} (h : ∀ f ∈ path, f.holds σ) : ∀ f ∈ disjoined path, f.holds σ := by
  intro f m
  obtain ⟨g,mem,m⟩ := List.mem_flatMap.mp m
  split at m
  · next w =>
    obtain ⟨v,inside,rfl⟩ := List.mem_map.mp m
    exact W.zeros_den h 16 w (h _ mem) v inside
  · cases m

omit H in
theorem Law.equations_hold {v : List Nat} {n : Nat} {l : Law} (h : l.holds v n) :
    ∀ e ∈ l.equations, e.1.den v n = e.2.den v n := by
  induction l with
  | rel r a b =>
    cases r with
    | eq => intro e m; cases List.mem_singleton.mp m; exact h
    | _ => nofun
  | and a b iha ihb =>
    intro e m
    rcases List.mem_append.mp m with m | m
    · exact iha h.1 e m
    · exact ihb h.2 e m
  | _ => nofun

theorem Num.choices_den {args : List W} {x : Num} {ws : List W} (h : x.choices args = some ws) (n : Nat) :
    ∃ w ∈ ws, x.den (args.map (W.den σ)) n = w.den σ := by
  induction x generalizing ws with
  | arg i =>
    simp only [Num.choices,Option.map_eq_some_iff] at h
    obtain ⟨w,at_,rfl⟩ := h
    exact ⟨w,List.mem_singleton.mpr rfl,by simp [Num.den,at_]⟩
  | lit k =>
    simp only [Num.choices] at h
    split at h
    · next small => cases h; exact ⟨_,List.mem_singleton.mpr rfl,by rw [W.den,Nat.mod_eq_of_lt small]; rfl⟩
    · cases h
  | test r a b x y _ _ ihx ihy =>
    simp only [Num.choices] at h
    split at h
    · next one two =>
      cases h
      rw [Num.den]
      split
      · obtain ⟨w,m,e⟩ := ihx one; exact ⟨w,List.mem_append_left _ m,e⟩
      · obtain ⟨w,m,e⟩ := ihy two; exact ⟨w,List.mem_append_right _ m,e⟩
    · cases h
  | _ => cases h

theorem origins_den {path : List Fact} (h : ∀ f ∈ path, f.holds σ) {i : Nat} {ws : List W} (m : ws ∈ origins path i) :
    ∃ w ∈ ws, (W.var i).den σ = w.den σ := by
  obtain ⟨f,mf,m⟩ := List.mem_flatMap.mp m
  split at m
  · next l args =>
    obtain ⟨x,me,e⟩ := List.mem_filterMap.mp m
    split at e
    · next left =>
      obtain ⟨v,mv,this⟩ := Num.choices_den (σ := σ) left 0
      cases List.mem_singleton.mp mv
      obtain ⟨w,mw,is⟩ := Num.choices_den (σ := σ) e 0
      exact ⟨w,mw,by rw [← is,← this]; exact Law.equations_hold (h _ mf) _ me⟩
    · cases e
  · cases m

theorem topOf_le (wf : σ.WF) {path : List Fact} (h : ∀ f ∈ path, f.holds σ) {ws : List W} {w : W} (m : w ∈ ws) :
    w.den σ ≤ topOf path ws := by
  induction ws with
  | nil => cases m
  | cons a as ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact Nat.le_trans (w.top_le wf h) (Nat.le_max_left _ _)
    · exact Nat.le_trans (ih m) (Nat.le_max_right _ _)

omit H in
theorem _root_.Hence.Core.Package.reach_le {xs : List (String × Place)} : ∀ x ∈ xs, x.2.shift + P.room x.1 x.2 ≤ reachOf P.room xs := by
  induction xs with
  | nil => exact nofun
  | cons y ys ih =>
    intro x m
    change _ ≤ max _ (reachOf P.room ys)
    rcases List.mem_cons.mp m with rfl | m
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih x m) (Nat.le_max_right _ _)

omit H in
/-- A word ends where its highest value does. -/
theorem _root_.Hence.Core.Package.hold_reach {w : Words} {c : Storage.Cell} (fit : P.Fitting w c) :
    P.hold w c < 2^reachOf P.room (P.among c.entry c.field) := by
  unfold Package.hold
  unfold Package.Fitting at fit
  generalize P.among c.entry c.field = xs at fit
  induction xs with
  | nil => exact Nat.two_pow_pos _
  | cons y ys ih =>
    have more (a b : Nat) (n : Nat) (h : n < 2^a) (le : a ≤ b) : n < 2^b := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) le)
    refine Nat.or_lt_two_pow (more (y.2.shift + P.room y.1 y.2) _ _ ?_ (Nat.le_max_left _ _))
      (more _ _ _ (ih fun x m => fit x (List.mem_cons_of_mem _ m)) (Nat.le_max_right _ _))
    rw [Nat.shiftLeft_eq,Nat.pow_add,Nat.mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (fit y List.mem_cons_self) (Nat.two_pow_pos _)

theorem Leaf.sized_holds (h : l.Placed P σ s) {es : List Nat} (known : Grounded P σ s es) (n : Nat) :
    ∀ w, ∀ f ∈ l.sized P P.room es n w, f.holds σ := by
  induction n with
  | zero => intro w f m; cases m
  | succ n ih =>
    intro w f m
    rw [Leaf.sized] at m
    obtain ⟨v,-,m⟩ := List.mem_flatMap.mp m
    split at m
    · split at m
      · exact ih _ f m
      · obtain ⟨ws,from_,m⟩ := List.mem_flatMap.mp m
        dsimp only at m
        split at m
        · next small =>
          cases List.mem_singleton.mp m
          obtain ⟨w,mw,is⟩ := origins_den h.path from_
          have below : ∀ f ∈ ws.flatMap (l.sized P P.room es n), f.holds σ := fun f m =>
            (List.mem_flatMap.mp m).elim fun v m => ih v f m.2
          have le := topOf_le h.wf (holds_append below h.path) mw
          change flag ((W.var _).den σ < _ % modulus) ≠ 0
          rw [is,Nat.mod_eq_of_lt small]
          unfold flag; rw [ite_eq_left (Nat.lt_succ_of_le le)]; decide
        · cases m
    · next e k =>
      split at m
      · next at_ =>
        split at m
        · next t _ _ keyless place =>
          split at m
          · next b bound =>
            cases List.mem_singleton.mp m
            obtain ⟨c,spot,both⟩ := Option.map_eq_some_iff.mp place
            simp only [Prod.mk.injEq] at both
            obtain ⟨table,empty⟩ := both
            have is := spotOf_is h.wf (holds_append (ih k) h.path) h.asks (fun _ m => Storage.Collides.keccak h.safe m) spot
            have value : (W.sel e k).den σ = σ.tables s e t (c.keys.map (W.den σ)) := by
              change _ = spread (σ.tables s e) t .whole _
              refine Eq.trans ?_ (P.hold_alone (w := spread (σ.tables s e)) (c := c.cell σ) table rfl)
              rw [W.den,← is.slot]
              exact (known e at_).1.read is.valid is.asked
            have ⟨low,small⟩ : σ.tables s e t (c.keys.map (W.den σ)) < b ∧ b < modulus := by
              unfold Package.limitAt at bound
              have typed (lim : P.limit t = some b) : σ.tables s e t (c.keys.map (W.den σ)) < b ∧ b < modulus := by
                refine ⟨(known e at_).2.limit t _ lim _,?_⟩
                simp only [Package.limit,Option.filter_eq_some_iff,decide_eq_true_eq] at lim
                exact lim.2.2
              split at bound
              · next keys =>
                cases inv : P.below t with
                | some b' =>
                  rw [inv,Option.some_or] at bound
                  cases bound
                  rw [List.isEmpty_iff.mp (empty.trans keys),List.map_nil]
                  refine ⟨(known e at_).2.below t _ inv,?_⟩
                  simp only [Package.below,Option.filter_eq_some_iff,decide_eq_true_eq] at inv
                  exact inv.2
                | none => rw [inv,Option.none_or] at bound; exact typed bound
              · rw [Option.none_or] at bound; exact typed bound
            change flag ((W.sel e k).den σ < b % modulus) ≠ 0
            rw [value,Nat.mod_eq_of_lt small]
            unfold flag; rw [ite_eq_left low]; decide
          · cases m
        · next xs _ _ place =>
          split at m
          · next low =>
            cases List.mem_singleton.mp m
            obtain ⟨c,spot,both⟩ := Option.map_eq_some_iff.mp place
            have table := (Prod.mk.inj both).1
            have is := spotOf_is h.wf (holds_append (ih k) h.path) h.asks (fun _ m => Storage.Collides.keccak h.safe m) spot
            have value : (W.sel e k).den σ = P.hold (spread (σ.tables s e)) (c.cell σ) := by
              rw [W.den,← is.slot]
              exact (known e at_).1.read is.valid is.asked
            have least := P.reach_le (xs := P.among c.entry c.field)
            rw [table] at least
            have under := P.hold_reach (w := spread (σ.tables s e)) (c := c.cell σ) fun x m =>
              (known e at_).2.fits x.1 x.2 (by have := least x (table ▸ m); omega) _ (c.small h.wf)
            change flag ((W.sel e k).den σ < 2^reachOf P.room xs % modulus) ≠ 0
            rw [value,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) low)]
            unfold flag; rw [ite_eq_left (table ▸ under)]; decide
          · cases m
        · cases m
      · cases m
    · cases m

theorem Leaf.spot_is (h : l.Placed P σ s) {es : List Nat} (known : Grounded P σ s es) {k : W} {c : Spot}
    {xs : List (String × Place)} (e : l.spot P P.room es k = some (c,xs)) : c.Is P.layout σ k ∧ P.among c.entry c.field = xs := by
  simp only [Leaf.spot,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at e
  obtain ⟨d,hd,e⟩ := e
  split at e <;> cases e
  refine ⟨?_,rfl⟩
  unfold Leaf.cell at hd
  split at hd
  · next found => cases hd; exact spotOf_is h.wf h.path h.asks (fun _ m => Storage.Collides.keccak h.safe m) found
  · exact spotOf_is h.wf (holds_append (l.sized_holds h known 4 k) (holds_append (disjoined_holds h.path) h.path)) h.asks
      (fun _ m => Storage.Collides.keccak h.safe m) hd

/-- A loaded word is what the tables prescribe for its cell. -/
theorem word_den (h : l.Placed P σ s) {es : List Nat} (known : Grounded P σ s es) {k : W} {c : Spot}
    {xs : List (String × Place)} {n : Nat} (here : Stored P σ s n) (e : l.spot P P.room es k = some (c,xs)) :
    (W.sel n k).den σ = P.hold (spread (σ.tables s n)) (c.cell σ) := by
  have ⟨i,_⟩ := l.spot_is h known e
  rw [W.den,← i.slot]
  exact here.read i.valid i.asked

theorem W.field_den (w : W) {s n : Nat} (small : s < 256) (fits : n ≤ 256) : (w.field s n).den σ = part s n (w.den σ) := by
  have low : ones n < modulus := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) fits
    have := Nat.two_pow_pos n
    unfold ones modulus; omega
  have moved : (if s = 0 then w else .bin .shr (.lit s) w : W).den σ = w.den σ >>> s := by
    split
    · next z => rw [z,Nat.shiftRight_zero]
    · rw [W.den,W.den,Nat.mod_eq_of_lt (Nat.lt_trans small (by decide))]; rfl
  unfold W.field
  rw [W.den,moved,W.den,Nat.mod_eq_of_lt low]
  exact Nat.and_two_pow_sub_one_eq_mod _ _

omit H in
theorem Sized.fitting (h : Sized P s) {c : Storage.Cell} (small : ∀ k ∈ c.keys, k < modulus)
    (narrow : ∀ x ∈ P.among c.entry c.field, P.room x.1 x.2 < 256) :
    P.Fitting (spread s) c := fun x m => h.fits x.1 x.2 (narrow x m) _ small

/-- Each of these terms is the value of its place. -/
theorem valuesOf_den (parted : P.Parted) (sized : Sized P s) {c : Storage.Cell} (small : ∀ k ∈ c.keys, k < modulus) {w : W}
    (is : w.den σ = P.hold (spread s) c) : ∀ y ∈ valuesOf P.room (P.among c.entry c.field) w,
      y.1 ∈ P.among c.entry c.field ∧ y.2.den σ = spread s y.1.1 y.1.2.part c.keys := by
  have cut (x : String × Place) (m : x ∈ P.among c.entry c.field)
      (more : ¬ (P.among c.entry c.field = [x] ∧ x.2.shift = 0)) :
      (w.field x.2.shift (P.room x.1 x.2)).den σ = spread s x.1 x.2.part c.keys := by
    have ends := parted.within x (Package.among_iff.mp m).1
    have pos := P.room_pos x.1 x.2
    rw [W.field_den w (by omega) (by omega),is]
    refine (parted.value (sized.fitting small fun y my => ?_) m).symm
    refine Nat.not_le.mp fun wide => ?_
    have ⟨one,zero⟩ := parted.alone my wide
    rw [one,List.mem_singleton] at m
    exact more ⟨m ▸ one,m ▸ zero⟩
  intro y my
  unfold valuesOf at my
  split at my
  · next x one =>
    split at my
    · next zero =>
      cases List.mem_singleton.mp my
      exact ⟨by rw [one]; exact List.mem_singleton_self _,by dsimp only; rw [is,P.hold_alone one zero]⟩
    · next more =>
      cases List.mem_singleton.mp my
      have m : x ∈ P.among c.entry c.field := by rw [one]; exact List.mem_singleton_self _
      exact ⟨m,cut x m fun no => more no.2⟩
  · next xs more =>
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp my
    exact ⟨m,cut x m fun no => more x no.1⟩

omit H in
theorem valuesOf_fst (P : Package) (xs : List (String × Place)) (w : W) : (valuesOf P.room xs w).map (·.1) = xs := by
  unfold valuesOf
  split
  · split <;> rfl
  · rw [List.map_map]; exact List.map_id' _

theorem slicesOf_are (parted : P.Parted) (sized : Sized P s) {c : Storage.Cell} (small : ∀ k ∈ c.keys, k < modulus) {w : W} {l : Slices}
    (is : w.den σ = P.hold (spread s) c) (e : slicesOf P.room (P.among c.entry c.field) w = some l) : l.Are σ w := by
  unfold slicesOf at e
  split at e <;> cases e
  next narrow =>
  simp only [List.all_eq_true,decide_eq_true_eq] at narrow
  have each := valuesOf_den parted sized small is
  constructor
  · rw [is,List.foldr_map]
    unfold Package.hold
    conv => lhs; rw [← valuesOf_fst P (P.among c.entry c.field) w,List.foldr_map]
    exact or_congr (f := fun y : (String × Place) × W => spread s y.1.1 y.1.2.part c.keys <<< y.1.2.shift)
      (g := fun y => y.2.den σ <<< y.1.2.shift) fun y m => by rw [(each y m).2]
  · intro x m
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
    dsimp only
    rw [(each y my).2]
    exact sized.fits _ _ (narrow _ (each y my).1) _ small

omit H in
private theorem looked_up {α β : Type} [BEq α] [LawfulBEq α] {xs : List (α × β)} {a : α} {b : β} (h : xs.lookup a = some b) :
    (a,b) ∈ xs := by
  obtain ⟨l,r,rfl,_⟩ := List.lookup_eq_some_iff.mp h
  exact List.mem_append_right _ List.mem_cons_self

theorem Leaf.known_are (parted : P.Parted) (h : l.Placed P σ s) {es : List Nat} (known : Grounded P σ s es) (parts : List W) :
    ∀ w x, l.known P P.room es parts w = some x → Slices.Are x σ w := by
  intro w x found
  unfold Leaf.known at found
  split at found
  · cases found
  split at found
  · next n k =>
    obtain ⟨v,_,here⟩ := List.mem_filterMap.mp (looked_up found)
    simp only [Option.map_eq_some_iff,Prod.mk.injEq] at here
    obtain ⟨y,is,v_is,y_is⟩ := here
    rw [v_is,y_is] at is
    change (if n ∈ es then (l.spot P P.room es k).bind fun (_,xs) => slicesOf P.room xs (.sel n k) else none) = _ at is
    split at is
    · next at_ =>
      obtain ⟨⟨c,xs⟩,spot,is⟩ := Option.bind_eq_some_iff.mp is
      have ⟨_,among⟩ := l.spot_is h known spot
      subst among
      exact slicesOf_are (c := c.cell σ) parted (known n at_).2 (c.small h.wf) (word_den h known (known n at_).1 spot) is
    · cases is
  · cases found

theorem fields_den (h : l.Placed P σ s) {cells : W → Option Slices} (are : ∀ w x, cells w = some x → Slices.Are x σ w)
    {e : W × W} (m : e ∈ l.fields cells) : e.1.den σ = e.2.den σ := by
  obtain ⟨w,_,e⟩ := List.mem_filterMap.mp m
  dsimp only at e
  split at e <;> cases e
  rw [W.slice_den h.wf h.path are 64 0 256 w (by decide) (by decide)]
  unfold part
  rw [Nat.shiftRight_zero]
  exact (Nat.mod_eq_of_lt (W.den_lt h.wf w)).symm

/-- What the values of one loaded word are. -/
theorem read_den (parted : P.Parted) (h : l.Placed P σ s) {es : List Nat} (known : Grounded P σ s es) {k : W} {c : Spot}
    {xs : List (String × Place)} {n : Nat} (here : Stored P σ s n) (sized : Sized P (σ.tables s n))
    (e : l.spot P P.room es k = some (c,xs)) : ∀ y ∈ valuesOf P.room xs (.sel n k),
      y.2.den σ = spread (σ.tables s n) y.1.1 y.1.2.part (c.keys.map (W.den σ)) ∧ y.2.den σ < 2^P.room y.1.1 y.1.2 := by
  have ⟨_,among⟩ := l.spot_is h known e
  subst among
  intro y m
  have same := (valuesOf_den (c := c.cell σ) parted sized (c.small h.wf) (word_den h known here e) y m).2
  refine ⟨same,?_⟩
  by_cases narrow : P.room y.1.1 y.1.2 < 256
  · rw [same]; exact sized.fits _ _ narrow _ (c.small h.wf)
  · exact Nat.lt_of_lt_of_le (y.2.den_lt h.wf) (Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp narrow))

theorem keysEqual_den (as bs : List W) :
    (keysEqual as bs).den σ = flag (as.map (W.den σ) = bs.map (W.den σ)) := by
  fun_induction keysEqual with
  | case1 => rfl
  | case2 a b => exact flag_congr (by simp)
  | case3 a as b bs _ ih =>
    rw [W.den,Bin.eval,ih,W.den,Bin.eval]
    unfold flag
    by_cases x : a.den σ = b.den σ <;> by_cases y : as.map (W.den σ) = bs.map (W.den σ) <;> simp [x,y]
  | case4 as bs h1 h2 h3 =>
    refine ((flag_congr (q := False) (iff_false_intro fun e => ?_)).trans rfl).symm
    cases as <;> cases bs
    · exact h1 rfl rfl
    · cases e
    · cases e
    · exact h3 _ _ _ _ rfl rfl

theorem compare_den (sane : P.sane = true) (h : l.Placed P σ s) {es : List Nat} (known : Grounded P σ s es) {t : W} {e : W × W}
    (ok : l.compare P P.room es t = some e) : e.1.den σ = e.2.den σ := by
  simp only [Package.sane,Bool.and_eq_true] at sane
  unfold Leaf.compare at ok
  split at ok
  · next a b =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨⟨c,_⟩,hc,⟨d,_⟩,hd,rfl⟩ := ok
    have ⟨i,_⟩ := l.spot_is h known hc
    have ⟨j,_⟩ := l.spot_is h known hd
    have iff := Storage.Layout.slot_eq_iff sane.1.1 h.safe i.valid j.valid i.asked j.asked
    rw [i.slot,j.slot] at iff
    dsimp only
    split
    · next same =>
      rw [keysEqual_den]
      refine flag_congr (iff.trans ?_)
      simp [Spot.cell,same]
    · next differ =>
      refine (flag_congr (q := False) ?_).trans rfl
      rw [iff]
      refine iff_false_intro fun e => differ ?_
      exact ⟨congrArg Storage.Cell.entry e,congrArg Storage.Cell.field e⟩
  · contradiction

/-- What the rows of one write change. -/
theorem written_at (parted : P.Parted) {c : Spot} (val : String × Place → W) (w : Words) (xs : List (String × Place))
    (sub : ∀ x ∈ xs, x ∈ P.places) (x : String × Place) (mx : x ∈ P.places) (ks : List Nat) :
    written σ (xs.map fun x => ⟨x.1,c.keys,val x,x.2.part⟩) w x.1 x.2.part ks =
      if x ∈ xs ∧ ks = c.keys.map (W.den σ) then (val x).den σ else w x.1 x.2.part ks := by
  induction xs with
  | nil => rw [ite_eq_right fun no => List.not_mem_nil no.1]; rfl
  | cons y xs ih =>
    have rest := ih fun z m => sub z (List.mem_cons_of_mem _ m)
    change (if (x.1 = y.1 ∧ x.2.part = y.2.part) ∧ ks = c.keys.map (W.den σ) then (val y).den σ else
      written σ (xs.map fun x => ⟨x.1,c.keys,val x,x.2.part⟩) w x.1 x.2.part ks) = _
    by_cases same : x = y
    · subst same
      by_cases keys : ks = c.keys.map (W.den σ)
      · rw [ite_eq_left ⟨⟨rfl,rfl⟩,keys⟩,ite_eq_left ⟨List.mem_cons_self,keys⟩]
      · rw [ite_eq_right fun no => keys no.2,rest,ite_eq_right fun no => keys no.2,ite_eq_right fun no => keys no.2]
    · rw [ite_eq_right fun no => same (nodup_same parted.names mx (sub y List.mem_cons_self) (Prod.ext no.1.1 no.1.2)),rest]
      by_cases inside : x ∈ xs ∧ ks = c.keys.map (W.den σ)
      · rw [ite_eq_left inside,ite_eq_left ⟨List.mem_cons_of_mem _ inside.1,inside.2⟩]
      · rw [ite_eq_right inside,ite_eq_right fun no => inside ⟨(List.mem_cons.mp no.1).resolve_left same,no.2⟩]

omit H in
theorem among_places {e f : Nat} : ∀ x ∈ P.among e f, x ∈ P.places := fun _ m => (Package.among_iff.mp m).1

/-- A write to a cell changes the values that live there, and no other. -/
theorem hold_update (parted : P.Parted) {c : Spot} (val : String × Place → W) (w : Words) {v : Nat}
    (is : v = (P.among c.entry c.field).foldr (fun x n => (val x).den σ <<< x.2.shift ||| n) 0) :
    Storage.update (P.hold w) (c.cell σ) v =
      P.hold (written σ ((P.among c.entry c.field).map fun x => ⟨x.1,c.keys,val x,x.2.part⟩) w) := by
  funext d
  unfold Storage.update
  by_cases e : d = c.cell σ
  · subst e
    rw [ite_eq_left rfl,is]
    refine or_congr fun x m => congrArg (· <<< x.2.shift) ?_
    rw [written_at parted _ _ _ among_places x (among_places x m),ite_eq_left ⟨m,rfl⟩]
  · rw [ite_eq_right e]
    refine or_congr fun x m => congrArg (· <<< x.2.shift) ?_
    rw [written_at parted _ _ _ among_places x (among_places x m),ite_eq_right]
    rintro ⟨mx,keys⟩
    have a := Package.among_iff.mp m
    have b := Package.among_iff.mp mx
    refine e ?_
    obtain ⟨d1,d2,d3⟩ := d
    simp only [Spot.cell,Storage.Cell.mk.injEq]
    exact ⟨a.2.1.symm.trans b.2.1,keys,a.2.2.symm.trans b.2.2⟩

theorem thinnest_den {l : List (W × Nat)} (h : ∀ y ∈ l, y.1.den σ < 2^y.2) {w : W} : ∀ {n : Nat}, thinnest l w = some n → w.den σ < 2^n := by
  induction l with
  | nil => nofun
  | cons y l ih =>
    intro n e
    have ih := @ih fun z m => h z (List.mem_cons_of_mem _ m)
    change (if y.1 = w then some (match thinnest l w with | some n => min y.2 n | none => y.2) else thinnest l w) = some n at e
    split at e
    · next same =>
      have here := h y List.mem_cons_self
      rw [same] at here
      split at e <;> cases e
      · next m r =>
        rcases Nat.le_total y.2 m with le | le
        · rwa [Nat.min_eq_left le]
        · rw [Nat.min_eq_right le]; exact ih r
      · exact here
    · exact ih e

/-- A word whose bits all belong to places is what these places say. -/
theorem divide_den (h : l.Placed P σ s) (parted : P.Parted) {cells : W → Option Slices} {led : List Nat}
    (are : ∀ w x, cells w = some x → Slices.Are x σ w) {v : W} {c : Spot}
    (mask : v.bits cells led l.state.path 64 ||| Slices.mask ((P.among c.entry c.field).map fun x =>
        (x.2.shift,P.room x.1 x.2,.lit 0)) = Slices.mask ((P.among c.entry c.field).map fun x => (x.2.shift,P.room x.1 x.2,.lit 0))) :
    v.den σ = (P.among c.entry c.field).foldr (fun x n =>
      (v.slice cells led l.state.path 64 x.2.shift (P.room x.1 x.2)).den σ <<< x.2.shift ||| n) 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [or_bits,Bool.eq_iff_iff,List.any_eq_true]
  have value (x : String × Place) (m : x ∈ P.among c.entry c.field) :
      (v.slice cells led l.state.path 64 x.2.shift (P.room x.1 x.2)).den σ = part x.2.shift (P.room x.1 x.2) (v.den σ) := by
    have ends := parted.within x (Package.among_iff.mp m).1
    have pos := P.room_pos x.1 x.2
    exact W.slice_den h.wf h.path are 64 _ _ v (by omega) (by omega)
  constructor
  · intro on
    have : (v.bits cells led l.state.path 64 ||| Slices.mask ((P.among c.entry c.field).map fun x =>
        (x.2.shift,P.room x.1 x.2,.lit 0))).testBit i = true := by
      rw [Nat.testBit_or,W.bits_den h.wf h.path are 64 v i on]; rfl
    rw [mask,Slices.mask_bit,List.any_map,List.any_eq_true] at this
    obtain ⟨x,m,inside⟩ := this
    simp only [Function.comp,Bool.and_eq_true,decide_eq_true_eq] at inside
    refine ⟨x,m,?_⟩
    rw [value x m,Nat.testBit_shiftLeft,part_bit,decide_eq_true inside.2,show x.2.shift + (i-x.2.shift) = i by omega,on]
    simpa using inside.1
  · rintro ⟨x,m,on⟩
    rw [value x m,Nat.testBit_shiftLeft,part_bit] at on
    simp only [Bool.and_eq_true,decide_eq_true_eq] at on
    rw [show x.2.shift + (i-x.2.shift) = i by omega] at on
    exact on.2.2

/-- The rows of a write say together what is written, if every one of these values fits its place. -/
theorem row_den (h : l.Placed P σ s) (parted : P.Parted) {es : List Nat} (known : Grounded P σ s es)
    {cells : W → Option Slices} (are : ∀ w x, cells w = some x → Slices.Are x σ w) {k v : W} {rows : List Row}
    (ok : l.row P P.room es cells (k,v) = .ok rows) : ∃ (c : Spot) (val : String × Place → W), c.Is P.layout σ k ∧
      rows = ((P.among c.entry c.field).map fun x => ⟨x.1,c.keys,val x,x.2.part⟩) ∧
      ((∀ x ∈ P.among c.entry c.field, P.room x.1 x.2 < 256 → (val x).den σ < 2^P.room x.1 x.2) →
        v.den σ = (P.among c.entry c.field).foldr (fun x n => (val x).den σ <<< x.2.shift ||| n) 0) := by
  have split_ {c : Spot} {xs : List (String × Place)} (e : l.spot P P.room es k = some (c,xs))
      (ok : l.divide P.room cells v c xs = .ok rows) : ∃ (c : Spot) (val : String × Place → W), c.Is P.layout σ k ∧
      rows = ((P.among c.entry c.field).map fun x => ⟨x.1,c.keys,val x,x.2.part⟩) ∧
      ((∀ x ∈ P.among c.entry c.field, P.room x.1 x.2 < 256 → (val x).den σ < 2^P.room x.1 x.2) →
        v.den σ = (P.among c.entry c.field).foldr (fun x n => (val x).den σ <<< x.2.shift ||| n) 0) := by
    have ⟨is,among⟩ := l.spot_is h known e
    subst among
    unfold Leaf.divide at ok
    dsimp only at ok
    split at ok
    · next mask => cases ok; exact ⟨c,_,is,rfl,fun _ => divide_den h parted are mask⟩
    split at ok <;> cases ok
    next fine =>
    obtain ⟨mask,stated⟩ := fine
    refine ⟨c,_,is,rfl,fun fits => divide_den h parted ?_ mask⟩
    intro w x e
    split at e
    · next n thin =>
      cases e
      refine ⟨by simp,fun y m => ?_⟩
      rw [List.mem_singleton.mp m]
      refine thinnest_den (fun y m => ?_) thin
      obtain ⟨⟨a,x⟩,my,rfl⟩ := List.mem_map.mp m
      dsimp only
      obtain ⟨z,mz,same⟩ := List.mem_map.mp (stated _ my)
      simp only [Row.mk.injEq,true_and] at same
      obtain ⟨⟨_,b⟩,_,mx⟩ := List.mem_flatMap.mp my
      split at mx
      · cases mx
      obtain ⟨x',mx,e⟩ := List.mem_map.mp mx
      cases e
      have ⟨mx,narrow⟩ := List.mem_filter.mp mx
      simp only [decide_eq_true_eq] at narrow
      have : z = x := nodup_same parted.names (among_places z mz) (among_places x mx) (Prod.ext same.1 same.2.2)
      subst this
      have := fits z mz narrow.2.1
      rwa [same.2.1] at this
    · exact are w x e
  unfold Leaf.row at ok
  dsimp only at ok
  split at ok
  · next c x e =>
    split at ok
    · next zero =>
      cases ok
      have ⟨is,among⟩ := l.spot_is h known e
      refine ⟨c,fun _ => v,is,by rw [among]; rfl,fun _ => ?_⟩
      rw [among,List.foldr_cons,List.foldr_nil,zero,Nat.shiftLeft_zero,Nat.or_zero]
    · exact split_ e ok
  · next c xs _ e => exact split_ e ok
  · cases ok

omit H in
theorem written_append [Hash] (rs ts : List Row) (w : Words) : written σ (rs ++ ts) w = written σ rs (written σ ts w) := by
  unfold written; rw [List.foldr_append]

/-- A value that does not fit its place, in the word at this slot. -/
def Spoilt (P : Package) (σ : Val) (w : Words) (k : Nat) : Prop := ∃ (c : Storage.Cell) (x : String × Place),
  P.layout.Valid c ∧ P.layout.Asked σ.asked c ∧ P.layout.slot c = k ∧ (∀ k ∈ c.keys, k < modulus) ∧
    x ∈ P.among c.entry c.field ∧ P.room x.1 x.2 < 256 ∧ ¬ w x.1 x.2.part c.keys < 2^P.room x.1 x.2

/-- The writes leave what their rows say, except where a value does not fit. A later write to the same word covers an
earlier one, so only the values at the end count. -/
theorem rows_stand (sane : P.sane = true) (h : l.Placed P σ s) {es : List Nat} (known : Grounded P σ s es)
    {cells : W → Option Slices} (are : ∀ w x, cells w = some x → Slices.Are x σ w)
    {ws : Writes} {rows : List (List Row)} {n : Nat} (here : Stored P σ s n) (ok : ws.mapM (l.row P P.room es cells) = .ok rows) :
    ∃ words : Nat → Nat,
      Storage.Represents P.layout σ.asked words (P.hold (written σ rows.flatten (spread (σ.tables s n)))) σ.left ∧
      ∀ k, words k = ws.over σ (σ.store n) k ∨ Spoilt P σ (written σ rows.flatten (spread (σ.tables s n))) k := by
  simp only [Package.sane,Bool.and_eq_true] at sane
  have parted := P.housed_parted sane.1.2
  induction ws generalizing rows with
  | nil => cases ok; exact ⟨_,here,fun _ => .inl rfl⟩
  | cons w ws ih =>
    obtain ⟨k,v⟩ := w
    simp only [List.mapM_cons,bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · contradiction
    next row hr =>
    split at ok <;> cases ok
    next rest ht =>
    have ⟨c,val,i,is,whole⟩ := row_den h parted known are hr
    obtain ⟨words,stand,same⟩ := ih ht
    rw [List.flatten_cons,written_append]
    generalize written σ rest.flatten (spread (σ.tables s n)) = old at stand same
    subst is
    have new := stand.write sane.1.1 h.safe i.valid i.asked
      ((P.among c.entry c.field).foldr (fun x n => (val x).den σ <<< x.2.shift ||| n) 0)
    rw [hold_update parted val old rfl] at new
    refine ⟨_,new,fun j => ?_⟩
    change (if j = P.layout.slot (c.cell σ) then _ else words j) = (if j = k.den σ then v.den σ else Writes.over σ ws (σ.store n) j) ∨ _
    rw [i.slot]
    by_cases at_ : j = k.den σ
    · rw [ite_eq_left at_,ite_eq_left at_]
      by_cases fits : ∀ x ∈ P.among c.entry c.field, P.room x.1 x.2 < 256 → (val x).den σ < 2^P.room x.1 x.2
      · exact .inl (whole fits).symm
      · simp only [Classical.not_forall] at fits
        obtain ⟨x,m,narrow,no⟩ := fits
        refine .inr ⟨c.cell σ,x,i.valid,i.asked,i.slot.trans at_.symm,c.small h.wf,m,narrow,?_⟩
        rwa [written_at parted _ _ _ among_places x (among_places x m),ite_eq_left ⟨m,rfl⟩]
    · rw [ite_eq_right at_,ite_eq_right at_]
      refine (same j).imp_right fun ⟨d,x,valid,asked,slot,small,m,narrow,no⟩ => ⟨d,x,valid,asked,slot,small,m,narrow,?_⟩
      rwa [written_at parted _ _ _ among_places x (among_places x m),ite_eq_right]
      rintro ⟨mx,keys⟩
      have a := Package.among_iff.mp m
      have b := Package.among_iff.mp mx
      refine at_ ?_
      rw [← slot,← i.slot]
      obtain ⟨d1,d2,d3⟩ := d
      refine congrArg _ ?_
      simp only [Spot.cell,Storage.Cell.mk.injEq]
      exact ⟨a.2.1.symm.trans b.2.1,keys,a.2.2.symm.trans b.2.2⟩

/-- If the tables at the end are what the rows say and make sense, the storage represents them. -/
theorem rows_hold (sane : P.sane = true) (h : l.Placed P σ s) {es : List Nat} (known : Grounded P σ s es)
    {cells : W → Option Slices} (are : ∀ w x, cells w = some x → Slices.Are x σ w)
    {ws : Writes} {rows : List (List Row)} {n : Nat} (here : Stored P σ s n) (ok : ws.mapM (l.row P P.room es cells) = .ok rows)
    {t : Spec.State} (wrote : Held P σ rows.flatten (σ.tables s n) t) (sized : Sized P t) :
    Storage.Represents P.layout σ.asked (ws.over σ (σ.store n)) (P.cells t) σ.left := by
  obtain ⟨words,stand,same⟩ := rows_stand sane h known are here ok
  replace stand := stand.congr fun c v => wrote.holds v
  have : words = ws.over σ (σ.store n) := by
    funext k
    refine (same k).resolve_right fun ⟨c,x,valid,_,_,small,m,narrow,no⟩ => no ?_
    obtain ⟨_,e,f⟩ := Package.among_iff.mp m
    rw [← wrote x (among_places x m) c.keys (by rw [e,f]; exact valid)]
    exact sized.fits x.1 x.2 narrow _ small
  exact this ▸ stand

/-- The facts a condition may use besides the path. -/
structure Lowered.Holds (L : Lowered) (σ : Val) (s : Spec.State) : Prop where
  reads : ∀ r ∈ L.reads, r.term.den σ = r.part.at (r.keys.map (W.den σ)) (σ.tables s r.epoch r.table (r.part.keys (r.keys.map (W.den σ))))
  /-- Only the whole word is limited by the machine. What a field can be comes from its place. -/
  fits : ∀ r ∈ L.reads, r.term.den σ < 2^r.bits
  same : ∀ e ∈ L.same, e.1.den σ = e.2.den σ
  fields : ∀ e ∈ L.fields, e.1.den σ = e.2.den σ
  small : ∀ t ∈ L.words, s t [] < modulus
  later : ∀ e ∈ L.epochs, ∀ t ∈ L.words, σ.tables s e t [] < modulus

theorem Lowered.Holds.read {L : Lowered} (h : L.Holds σ s) (i : Nat) (r : Read) (at_ : L.reads[i]? = some r) :
    r.term.den σ = r.part.at (r.keys.map (W.den σ)) (σ.tables s r.epoch r.table (r.part.keys (r.keys.map (W.den σ)))) :=
  h.reads r (List.mem_of_getElem? at_)

theorem Lowered.Holds.fit {L : Lowered} (h : L.Holds σ s) (i : Nat) (r : Read) (at_ : L.reads[i]? = some r) :
    r.term.den σ < 2^r.bits := h.fits r (List.mem_of_getElem? at_)

/-- What a word shows fits a word. -/
theorem Lowered.Holds.read_small {L : Lowered} (h : L.Holds σ s) (wf : σ.WF) (i : Nat) (r : Read) (at_ : L.reads[i]? = some r) :
    r.part.at (r.keys.map (W.den σ)) (σ.tables s r.epoch r.table (r.part.keys (r.keys.map (W.den σ)))) < modulus :=
  h.read i r at_ ▸ W.den_lt wf _

theorem Lowered.Holds.field {L : Lowered} (h : L.Holds σ s) (i : Nat) (e : W × W) (at_ : L.fields[i]? = some e) :
    e.1.den σ = e.2.den σ := h.fields e (List.mem_of_getElem? at_)

/-- The tables after a call that left methods open fulfil the invariants again. -/
def Lowered.Later (P : Package) (L : Lowered) (σ : Val) (s : Spec.State) : Prop :=
  ∀ e ∈ L.epochs, Spec.Valid P.spec (σ.tables s e)

omit H in
private theorem mapM_mem {α β : Type} {f : α → Except String β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) {y : β} (m : y ∈ ys) : ∃ x ∈ xs, f x = .ok y := by
  induction xs generalizing ys with
  | nil => cases h; cases m
  | cons x xs ih =>
    simp only [List.mapM_cons,bind,Except.bind,pure,Except.pure] at h
    split at h
    · contradiction
    next z hz =>
    split at h <;> cases h
    next zs hs =>
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨x,List.mem_cons_self,hz⟩
    · obtain ⟨u,mu,hu⟩ := ih hs m
      exact ⟨u,List.mem_cons_of_mem _ mu,hu⟩

theorem words_small (wf : P.layout.WellFormed) (small : σ.WF) {n : Nat} (here : Stored P σ s n) {t : String}
    (m : t ∈ P.words) : σ.tables s n t [] < modulus := by
  obtain ⟨⟨u,p⟩,_,e⟩ := List.mem_filterMap.mp m
  dsimp only at e
  split at e
  · next slots at_ =>
    split at e
    · next ok =>
      cases e
      have cell := P.hold_alone (w := spread (σ.tables s n)) (c := ⟨p.entry,[],p.field⟩) ok.2.1 ok.2.2.2
      have valid : P.layout.Valid ⟨p.entry,[],p.field⟩ := ⟨_,at_,rfl,ok.1⟩
      have here := Storage.Represents.read here valid (fun b hb => by
        unfold Storage.Layout.preimages at hb
        dsimp only at hb
        rw [at_] at hb; cases hb)
      have low := small.store n _ (Storage.Layout.slot_lt wf valid)
      rw [here] at low
      change spread (σ.tables s n) t .whole [] < _
      rw [← ok.2.2.1]
      exact Nat.lt_of_le_of_lt (Nat.le_of_eq cell.symm) low
    · cases e
  · cases e

omit H in
/-- Every write is to a place of the package. -/
theorem Leaf.lower_places {L : Lowered} {first : Bool} (ok : l.lower P P.room first = .ok L) : ∀ r ∈ L.writes, ∃ x ∈ P.places, x.1 = r.table := by
  unfold Leaf.lower at ok
  simp only [bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  next rows hw =>
  split at ok <;> cases ok
  intro r m
  obtain ⟨rs,ms,m⟩ := List.mem_flatten.mp m
  obtain ⟨⟨k,v⟩,_,e⟩ := mapM_mem hw ms
  have among {c : Spot} {xs : List (String × Place)} (spot : l.spot P P.room (0 :: l.epochs) k = some (c,xs)) : ∀ x ∈ xs, x ∈ P.places := by
    unfold Leaf.spot at spot
    simp only [bind,Option.bind_eq_some_iff] at spot
    obtain ⟨_,_,spot⟩ := spot
    split at spot <;> cases spot
    exact fun x m => (Package.among_iff.mp m).1
  have divided {c : Spot} {xs : List (String × Place)} (ms : l.divide P.room (l.known P P.room (0 :: l.epochs) (l.terms.flatMap W.parts).eraseDups) v c xs = .ok rs)
      (known : ∀ x ∈ xs, x ∈ P.places) : ∃ x ∈ P.places, x.1 = r.table := by
    unfold Leaf.divide at ms
    dsimp only at ms
    split at ms
    · cases ms
      obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
      exact ⟨x,known x mx,rfl⟩
    · split at ms
      · cases ms
        obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
        exact ⟨x,known x mx,rfl⟩
      · cases ms
  unfold Leaf.row at e
  dsimp only at e
  split at e
  · next c x spot =>
    split at e
    · cases e
      cases List.mem_singleton.mp m
      exact ⟨x,among spot x List.mem_cons_self,rfl⟩
    · exact divided e (among spot)
  · next spot => exact divided e (among spot)
  · cases e

/-- The tables that the path wrote to last. -/
def Leaf.tables (l : Leaf) (σ : Val) (s : Spec.State) : Spec.State := σ.tables s l.state.epoch

theorem lone_small (wf : P.layout.WellFormed) (small : σ.WF) {n : Nat} (here : Stored P σ s n)
    (fixed : P.Fixed (σ.buf .code) (σ.tables s n)) {t : String} (m : t ∈ P.lone) : σ.tables s n t [] < modulus := by
  rcases List.mem_append.mp m with m | m
  · exact words_small wf small here m
  obtain ⟨h,mh,e⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp m)
  split at e
  · next one =>
    cases e
    have := fixed h mh
    rw [one.1,one.2.1] at this
    change _ = σ.tables s n h.field [] at this
    rw [← this]
    exact Nat.lt_of_lt_of_le (read_lt _ _) (Nat.pow_le_pow_right (by decide) one.2.2 : 256^h.bytes ≤ 256^32)
  · cases e

theorem lits_den {ks : List Nat} (small : ∀ k ∈ ks, k < modulus) : (ks.map W.lit).map (W.den σ) = ks := by
  rw [List.map_map]
  refine (List.map_congr_left fun k m => ?_).trans (List.map_id ks)
  exact (W.den.eq_def σ (.lit k)).trans (Nat.mod_eq_of_lt (small k m))

theorem series_den (wf : σ.WF) {path : List Fact} (holds : ∀ f ∈ path, f.holds σ) {w x : W} {h : Hole}
    (e : P.series path w = some (h,x)) {t : Spec.State} (fixed : P.Fixed (σ.buf .code) t) :
    (W.fetch .code w).den σ = h.part.of (t h.field [x.den σ]) := by
  unfold Package.series at e
  split at e
  · next a m y rowed =>
    split at e
    · next o ks span =>
      split at e
      · split at e <;> cases e
        next all =>
        rw [Bool.and_eq_true] at all
        obtain ⟨k,mk,is⟩ := W.span_has wf holds span
        have := List.all_eq_true.mp all.2 k mk
        simp only [Bool.and_eq_true,decide_eq_true_eq] at this
        obtain ⟨top,has⟩ := this
        obtain ⟨g,mg,here⟩ := List.any_eq_true.mp has
        obtain ⟨start,bytes,field,part,keys⟩ := of_decide_eq_true here
        have value := fixed g mg
        rw [bytes,start,field,part,keys,← is] at value
        rw [W.den,W.rowed_den wf holds rowed (by rw [is]; exact top)]
        exact value
      · cases e
    · cases e
  · cases e

/-- No word of a long string is a field of the code. -/
theorem series_plain {path : List Fact} {w x : W} {h : Hole} (e : P.series path w = some (h,x)) : h.part ≠ .long := by
  unfold Package.series at e
  split at e
  · next a m y rowed =>
    split at e
    · next o ks span =>
      split at e
      · next g found =>
        split at e
        · next all =>
          cases e
          simp only [Bool.and_eq_true,bne_iff_ne] at all
          exact all.1
        · cases e
      · cases e
    · cases e
  · cases e

omit H in
theorem Leaf.series_plain {es : List Nat} {w x : W} {g : Hole} (e : l.series P P.room es w = some (g,x)) : g.part ≠ .long := by
  unfold Leaf.series at e
  split at e
  · next found => cases e; exact Exec.series_plain found
  · exact Exec.series_plain e

theorem Leaf.series_den (h : l.Placed P σ s) {es : List Nat} (known : Grounded P σ s es) {w x : W} {g : Hole}
    (e : l.series P P.room es w = some (g,x)) {t : Spec.State} (fixed : P.Fixed (σ.buf .code) t) :
    (W.fetch .code w).den σ = g.part.of (t g.field [x.den σ]) := by
  unfold Leaf.series at e
  split at e
  · next found => cases e; exact Exec.series_den h.wf h.path found fixed
  · exact Exec.series_den h.wf (holds_append (l.sized_holds h known 4 w) (holds_append (disjoined_holds h.path) h.path)) e fixed

theorem etched_reads (here : l.Placed P σ s) {es : List Nat} (known : Grounded P σ s es) {parts : List W}
    (fixed : ∀ e ∈ es, P.Fixed (σ.buf .code) (σ.tables s e)) {r : Read}
    (m : r ∈ l.etched P P.room es parts) :
    r.term.den σ = r.part.at (r.keys.map (W.den σ)) (σ.tables s r.epoch r.table (r.part.keys (r.keys.map (W.den σ)))) := by
  obtain ⟨t,_,m⟩ := List.mem_flatMap.mp m
  split at m
  · next o =>
    obtain ⟨h,mh,m⟩ := List.mem_flatMap.mp m
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp m
    have ⟨mem,at_⟩ := List.mem_filter.mp mh
    obtain ⟨rfl,le,small,plain⟩ := of_decide_eq_true at_
    dsimp only
    obtain ⟨keys,at_⟩ := Piece.at_plain plain h.keys (σ.tables s e h.field h.keys)
    rw [W.word_cut here.wf le,lits_den small,keys,at_]
    exact fixed e me h mem
  · split at m
    · next h x e =>
      obtain ⟨n,me,rfl⟩ := List.mem_map.mp m
      dsimp only
      obtain ⟨keys,at_⟩ := Piece.at_plain (Exec.Leaf.series_plain e) [x.den σ] (σ.tables s n h.field [x.den σ])
      rw [List.map_cons,List.map_nil,keys,at_]
      exact l.series_den here known e (fixed n me)
    · cases m
  · cases m

/-- A value from the code is a word. -/
theorem etched_fits (here : l.Placed P σ s) {es : List Nat} {parts : List W} {r : Read} (m : r ∈ l.etched P P.room es parts) :
    r.term.den σ < 2^r.bits := by
  have whole : r.bits = 256 := by
    obtain ⟨t,_,m⟩ := List.mem_flatMap.mp m
    split at m
    · obtain ⟨h,_,m⟩ := List.mem_flatMap.mp m
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp m
      rfl
    · split at m
      · obtain ⟨n,_,rfl⟩ := List.mem_map.mp m
        rfl
      · cases m
    · cases m
  rw [whole]; exact W.den_lt here.wf _

theorem lower_holds (sane : P.sane = true) (h : l.Placed P σ s) {L : Lowered} {first_ : Bool}
    (fixed : first_ = false → ∀ e ∈ 0 :: l.epochs, P.Fixed (σ.buf .code) (σ.tables s e))
    (typed : Sized P s) (after : ∀ e ∈ l.epochs, Stored P σ s e ∧ Sized P (σ.tables s e)) (ok : l.lower P P.room first_ = .ok L) : L.Holds σ s ∧ L.epochs = l.epochs ∧
      (l.loops = false → ∀ t, Held P σ L.writes (l.tables σ s) t → Sized P t →
        Storage.Represents P.layout σ.asked (l.state.writes.over σ (σ.store l.state.epoch)) (P.cells t) σ.left) := by
  have first : Stored P σ s 0 := h.stands
  have all : Grounded P σ s (0 :: l.epochs) := fun e m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨first,typed⟩
    · exact after e m
  have known := fun e m => (after e m).1
  have wf : P.layout.WellFormed := by
    simp only [Package.sane,Bool.and_eq_true] at sane
    exact sane.1.1
  have parted := P.housed_parted (show P.housed = true by
    simp only [Package.sane,Bool.and_eq_true] at sane
    exact sane.1.2)
  have are := l.known_are parted h all (l.terms.flatMap W.parts).eraseDups
  unfold Leaf.lower at ok
  simp only [bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · contradiction
  next reads hr =>
  split at ok
  · contradiction
  next rows hw =>
  split at ok <;> cases ok
  next fine =>
  have both : ∀ r ∈ (if first_ = true then [] else l.etched P P.room (0 :: l.epochs) ((l.terms.flatMap W.parts).eraseDups ++ l.told).eraseDups) ++ reads.flatten,
      r.term.den σ = r.part.at (r.keys.map (W.den σ)) (σ.tables s r.epoch r.table (r.part.keys (r.keys.map (W.den σ)))) ∧
        r.term.den σ < 2^r.bits := fun r m => by
    rcases List.mem_append.mp m with m | m
    · split at m
      · cases m
      · next old => exact ⟨etched_reads h all (fixed (by simpa using old)) m,etched_fits h m⟩
    obtain ⟨rs,ms,m⟩ := List.mem_flatten.mp m
    obtain ⟨t,_,ht⟩ := mapM_mem hr ms
    unfold Leaf.read at ht
    split at ht
    · split at ht
      · contradiction
      next fine =>
      split at ht <;> cases ht
      next n _ _ _ _ _ e =>
      obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
      have here := all n (by
        by_cases z : n = 0
        · rw [z]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (Classical.not_not.mp fun no => fine ⟨z,no⟩))
      exact read_den parted h all here.1 here.2 e y my
    · cases ht; cases m
  refine ⟨⟨fun r m => (both r m).1,fun r m => (both r m).2,fun e m => ?_,fun e m => fields_den h are m,
    fun t m => ?_,fun e he t m => ?_⟩,rfl,fun once _ wrote sized => rows_hold sane h all are ?_ hw wrote sized⟩
  · obtain ⟨t,_,ht⟩ := List.mem_filterMap.mp m
    exact compare_den sane h all ht
  · dsimp only at m
    split at m
    · exact words_small (s := s) (n := 0) wf h.wf first m
    · next old => exact lone_small (s := s) (n := 0) wf h.wf first (fixed (by simpa using old) 0 List.mem_cons_self) m
  · dsimp only at m
    split at m
    · exact words_small wf h.wf (known e he) m
    · next old => exact lone_small wf h.wf (known e he) (fixed (by simpa using old) e (List.mem_cons_of_mem _ he)) m
  · by_cases z : l.state.epoch = 0
    · rw [z]; exact first
    · exact known _ (Classical.not_not.mp fun no => fine ⟨z,no,once⟩)

/-- What the path says about the tables at its start. It leaves out every place that the layout does not know. -/
def Leaf.glimpse (P : Package) (R : String → Place → Nat) (l : Leaf) : Lowered :=
  let parts := (l.terms.flatMap W.parts).eraseDups
  let known (t : W) : List Read := match l.read P R [0] t with
    | .ok rs => rs.filter (·.epoch = 0)
    | _ => []
  ⟨l.etched P R [0] (parts ++ l.told).eraseDups ++ parts.flatMap known,parts.filterMap (l.compare P R [0]),l.fields (l.known P R [0] parts),[],P.lone,[]⟩

theorem glimpse_holds (sane : P.sane = true) (h : l.Placed P σ s) (fixed : P.Fixed (σ.buf .code) s) (typed : Sized P s) : (l.glimpse P P.room).Holds σ s := by
  have first : Stored P σ s 0 := h.stands
  have all : Grounded P σ s [0] := fun e m => by cases List.mem_singleton.mp m; exact ⟨first,typed⟩
  have wf : P.layout.WellFormed := by
    simp only [Package.sane,Bool.and_eq_true] at sane
    exact sane.1.1
  have parted := P.housed_parted (show P.housed = true by
    simp only [Package.sane,Bool.and_eq_true] at sane
    exact sane.1.2)
  have both : ∀ r ∈ (l.glimpse P P.room).reads,
      r.term.den σ = r.part.at (r.keys.map (W.den σ)) (σ.tables s r.epoch r.table (r.part.keys (r.keys.map (W.den σ)))) ∧
        r.term.den σ < 2^r.bits := fun r m => by
    rcases List.mem_append.mp m with m | m
    · exact ⟨etched_reads h all (fun e me => by cases List.mem_singleton.mp me; exact fixed) m,etched_fits h m⟩
    obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp m
    split at ht
    · next rs e =>
      have ⟨m,z⟩ := List.mem_filter.mp ht
      have z := of_decide_eq_true z
      unfold Leaf.read at e
      split at e
      · split at e
        · contradiction
        split at e <;> cases e
        next at_ =>
        obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
        dsimp only at z
        subst z
        exact read_den parted h all first typed at_ y my
      · cases e; cases m
    · cases ht
  refine ⟨fun r m => (both r m).1,fun r m => (both r m).2,fun e m => ?_,fun e m => fields_den h (l.known_are parted h all _) m,
    fun t m => lone_small (s := s) (n := 0) wf h.wf first fixed m,nofun⟩
  · obtain ⟨t,_,ht⟩ := List.mem_filterMap.mp m
    exact compare_den sane h all ht

/-! ### Conditions of one method -/

/-- The call as the specification sees it. -/
def called (P : Package) (m : Spec.Method) (σ : Val) : List Nat :=
  Abi.trim P.spec.decoding m.inputs (Abi.received m.inputs (σ.frame.data.drop 4) (Abi.head σ.frame.data (Abi.words m.inputs)))

/-- The least calldata of a method that has a selector. Old code reads missing bytes as zeros. -/
def least (P : Package) (m : Spec.Method) : Nat := if P.spec.decoding.short then 0 else 4+32*Abi.words m.inputs

/-- The calldata has fewer than `n` bytes, or a string that does not lie inside of it. -/
def lacks (m : Spec.Method) (n : Nat) (σ : Val) : Prop :=
  σ.frame.data.length < n ∨
    Abi.lies m.inputs (σ.frame.data.drop 4) (Abi.head σ.frame.data (Abi.words m.inputs)) = false

instance (m : Spec.Method) (n : Nat) (σ : Val) : Decidable (lacks m n σ) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- What is known about the answers on a path of this method. Shorter calldata fails before any call. -/
def Leaf.Heeds (P : Package) (m : Spec.Method) (low : Nat) (l : Leaf) (σ : Val) (s : Spec.State) : Prop :=
  ¬ lacks m low σ → Sincere P.says (m.flow P.spec false s (ctx σ.base σ.frame) (called P m σ))
    (l.before.map (·.heard σ) ++ l.since.map (·.heard σ))

/-- Once the specification has come through these calls, the claim holds of what
remains of it. That it came so far was shown when the last of them began. -/
def Passed (p : Core.Spec) (cs : List Heard) (Q : Spec.Flow → Prop) (f : Spec.Flow) : Prop :=
  ∀ g, Follows f cs g → Stays p f cs → Q g

/-- The condition of one leaf of one method that needs `low` bytes of calldata. -/
def Leaf.Asks (P : Package) (m : Spec.Method) (low : Nat) (l : Leaf) (rows : List Row) (σ : Val)
    (s : Spec.State) : Prop :=
  let flow := m.flow P.spec false s (ctx σ.base σ.frame) (called P m σ)
  let old := l.before.map (·.heard σ)
  let new := l.since.map (·.heard σ)
  match l.kind with
  -- INVALID in the code is a static call that writes, or the source has the reason `invalid`
  | .fault => ¬ lacks m low σ ∧ ((σ.frame.readOnly = true ∧ m.view = false) ∨
      Passed P.spec old (fun f => ∃ n g, Follows f (new.take n) g ∧ g.Fails .invalid) flow)
  | .reverted => (lacks m low σ ∧ l.data.den σ = []) ∨
      (¬ lacks m low σ ∧ Passed P.spec old (fun f => ∃ why n g, Follows f (new.take n) g ∧ (g.Fails why ∨ l.Deserts σ why g) ∧
        .reverted (l.data.den σ) = Abi.exit P.spec why) flow)
  | .returned => ¬ lacks m low σ ∧ Passed P.spec old (fun f => ∃ r, Follows f new (.done r) ∧
      l.data.den σ = Abi.encode m.outputs r.values ∧
      logged σ l.calls ++ l.state.logs.reverse.map (SLog.den σ) = r.logs.map (Abi.log P.spec σ.frame.owner.val) ∧
      Wrote P σ rows (l.tables σ s) r.state ∧ P.spec.Backs r.state (σ.balance (newest l.state.sent))) flow

/-- The condition of a call that leaves methods open. Others see the tables that the
specification commits before it, and these are the ones that the code has written. The ether that is left covers them. -/
def Leaf.Offers (P : Package) (m : Spec.Method) (low : Nat) (l : Leaf) (rows : List Row) (σ : Val)
    (s : Spec.State) : Prop :=
  ¬ lacks m low σ ∧ match l.state.sent with
  | [] => False
  | x :: xs => Passed P.spec (l.before.map (·.heard σ)) (fun f => ∃ q t k,
      Follows f (l.since.map (·.heard σ)) (.call q (some ⟨t,x.during⟩) k) ∧
      Carries (x.asks σ) x.gas q ∧ Spec.Valid P.spec t ∧ Wrote P σ rows (l.tables σ s) t ∧
      P.spec.Backs t (unspent (σ.balance (newest xs)) (x.value.den σ)))
      (m.flow P.spec false s (ctx σ.base σ.frame) (called P m σ))

/-- What the calls that are over leave for a condition. -/
theorem past_known {f : Spec.Flow} (past : Past P σ f l.past) :
    ∀ e ∈ l.epochs, e ≠ 0 → Stored P σ s e ∧ P.Right (σ.buf .code) (σ.tables s e) := by
  intro e m nz
  unfold Leaf.epochs at m
  split at m
  · contradiction
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp m
  obtain ⟨mem,some_⟩ := List.mem_filter.mp mem
  have := (past.known x mem (by simpa using some_)).1
  have good := past.good x mem (by simpa using some_)
  unfold Stored Val.tables
  rw [ite_eq_right nz]
  exact ⟨this,good⟩

omit H in
private theorem find_unique {ms : List Spec.Method} {α : Type} [DecidableEq α] (key : Spec.Method → α)
    (nd : (ms.map key).Nodup) {m : Spec.Method} (mem : m ∈ ms) (q : Spec.Method → Bool)
    (hq : ∀ x, q x = true ↔ key x = key m) : ms.find? q = some m := by
  induction ms with
  | nil => cases mem
  | cons x xs ih =>
    simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and] at nd
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [List.find?_cons_of_pos ((hq _).mpr rfl)]
    · rw [List.find?_cons_of_neg (fun h => nd.1 m mem ((hq x).mp h).symm)]
      exact ih nd.2 mem

theorem method_input (sane : P.sane = true) {m : Spec.Method} (mem : m ∈ P.spec.methods)
    (sel : (Fact.test (isSelector (methodID m.canonical)) true).holds σ)
    (big : (Fact.test brief false).holds σ) :
    (Abi.input P.spec σ.frame.data =
      if lacks m (least P m) σ then .invalid else .method m.canonical (called P m σ)) ∧
    P.spec.methods.find? (·.canonical == m.canonical) = some m := by
  simp only [Package.sane,Abi.static,Bool.and_eq_true,decide_eq_true_eq] at sane
  have sel := of_decide_eq_true ((selector_test (methodID_lt _) true).mp sel)
  have big := of_decide_eq_false ((brief_test false).mp big)
  have find := find_unique (fun m => methodID m.canonical) sane.2.1.2 mem
    (fun x => decide (methodID x.canonical = read 4 σ.frame.data)) (by simp [sel])
  refine ⟨?_,find_unique (·.canonical) sane.2.2 mem _ (by simp)⟩
  unfold Abi.input Abi.target
  rw [ite_eq_right (by intro e; rw [e] at big; exact big (by decide)),ite_eq_right big,find]
  unfold lacks least called
  cases P.spec.decoding.short
  · simp only [and_true]; rfl
  · simp only [Bool.true_eq_false,and_false,false_or,if_true,Nat.not_lt_zero]

/-- Everything that a condition may use. -/
theorem lowered (sane : P.sane = true) {L : Lowered} (ok : l.lower P P.room = .ok L) (h : l.Assumes P σ s) {f : Spec.Flow}
    (past : Past P σ f l.past) : L.Holds σ s ∧ L.Later P σ s ∧
      (l.loops = false → ∀ t, Wrote P σ L.writes (l.tables σ s) t → Sized P t →
        Storage.Represents P.layout σ.asked (l.state.writes.over σ (σ.store l.state.epoch)) (P.cells t) σ.left) := by
  have first : Stored P σ s 0 := h.stands
  have known := past_known (s := s) past
  have ⟨eqs,same,stand⟩ := lower_holds sane h.toPlaced (fun _ e m => by
    by_cases z : e = 0
    · rw [z]; exact h.fixed
    · exact (known e ((List.mem_cons.mp m).resolve_left z) z).2.2) (.of_proper h.proper) (fun e m => by
    by_cases z : e = 0
    · rw [z]; exact ⟨first,.of_proper h.proper⟩
    · exact ⟨(known e m z).1,.of_proper (known e m z).2.1⟩) ok
  refine ⟨eqs,fun e m => ?_,fun once t wrote => stand once t wrote.kept⟩
  by_cases z : e = 0
  · rw [z]; exact h.valid
  · exact (known e (same ▸ m) z).2.1.1

/-- Every state that this entry commits makes sense. -/
theorem Leaf.Assumes.holds (sane : P.sane = true) (h : l.Assumes P σ s) : (P.entered σ s).Holds (Spec.Proper P.spec) := by
  simp only [Package.sane,Bool.and_eq_true] at sane
  exact Spec.enter_holds (Package.housed_keyed sane.1.2) h.real h.proper _

/-- So does every state that the rest commits after these calls. -/
theorem Past.ends {f g : Spec.Flow} {xs : List Sent} (past : Past P σ f xs) (good : f.Holds (Spec.Proper P.spec))
    (to : Follows f (xs.reverse.map (·.heard σ)) g) : g.Holds (Spec.Proper P.spec) :=
  to.holds good fun x m some_ => by
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
    exact (past.good y (List.mem_reverse.mp my) some_).1

/-- What is claimed of the rest of the specification, after the calls that it has answered. -/
theorem Passed.whole {Q : Spec.Flow → Prop} {f : Spec.Flow} (past : Past P σ f l.past)
    (h : Passed P.spec (l.before.map (·.heard σ)) Q f) :
    ∃ g, Q g ∧ ∀ (xs : List Heard) (r : Spec.Flow), Follows g xs r → Follows f (l.before.map (·.heard σ) ++ xs) r := by
  obtain ⟨⟨g,came⟩,stays⟩ := past.came
  exact ⟨g,h g came stays,fun _ _ a => came.append a⟩

theorem Leaf.heard_split (owed : l.owed = none) :
    l.heard σ = l.before.map (·.heard σ) ++ l.since.map (·.heard σ) := by
  have old : l.past = l.state.sent := by unfold Leaf.past; rw [owed]
  unfold Leaf.heard Leaf.calls
  rw [← List.map_append,← l.past_split,old]

/-- The two ways to end, for a method that the call has reached. -/
theorem Leaf.obeys (owed : l.owed = none) {m : Spec.Method} {low : Nat} {rows : List Row} {f : Spec.Flow}
    (flow : m.flow P.spec false s (ctx σ.base σ.frame) (called P m σ) = f) (long : ¬ lacks m low σ)
    (past : Past P σ f l.state.sent) (ask : l.Asks P m low rows σ s) :
    match l.kind with
    | .fault => (σ.frame.readOnly = true ∧ m.view = false) ∨ ∃ n g, Follows f ((l.heard σ).take n) g ∧ g.Fails .invalid
    | .reverted => ∃ why n g, Follows f ((l.heard σ).take n) g ∧ (g.Fails why ∨ l.Deserts σ why g) ∧
        .reverted (l.data.den σ) = Abi.exit P.spec why
    | .returned => ∃ r, Follows f (l.heard σ) (.done r) ∧ l.data.den σ = Abi.encode m.outputs r.values ∧
        logged σ l.calls ++ l.state.logs.reverse.map (SLog.den σ) = r.logs.map (Abi.log P.spec σ.frame.owner.val) ∧
        Wrote P σ rows (l.tables σ s) r.state ∧ P.spec.Backs r.state (σ.balance (newest l.state.sent)) := by
  have old : l.past = l.state.sent := by unfold Leaf.past; rw [owed]
  have heard := l.heard_split (σ := σ) owed
  unfold Leaf.Asks at ask
  dsimp only at ask
  rw [flow] at ask
  rw [← old] at past
  cases k : l.kind <;> rw [k] at ask <;> dsimp only at ask ⊢
  · obtain ⟨g,⟨r,follows,rest⟩,whole⟩ := ask.2.whole past
    exact ⟨r,by rw [heard]; exact whole _ _ follows,rest⟩
  · obtain ⟨g,⟨why,n,e,follows,rest⟩,whole⟩ := (ask.resolve_left fun x => long x.1).2.whole past
    refine ⟨why,(l.before.map (·.heard σ)).length + n,e,?_,rest⟩
    rw [heard,List.take_length_add_append]
    exact whole _ _ follows
  · refine ask.2.imp_right fun ask => ?_
    obtain ⟨g,⟨n,e,follows,fails⟩,whole⟩ := ask.whole past
    refine ⟨(l.before.map (·.heard σ)).length + n,e,?_,fails⟩
    rw [heard,List.take_length_add_append]
    exact whole _ _ follows

omit H in
theorem Leaf.fine_method (sane : P.sane = true) {m : Spec.Method} (mem : m ∈ P.spec.methods)
    {L : Lowered} (ok : l.lower P P.room = .ok L) {doors : List Nat} (owed : l.owed = none)
    (route : ∀ x ∈ (Way.method m).route P.spec, x ∈ l.state.path)
    (vc : ∀ [Hash] (σ : Val) (s : Spec.State), σ.WF → Spec.Valid P.spec s → l.state.holds σ →
      L.Holds σ s → P.Free doors σ s → L.Later P σ s → l.Spends P σ → l.Answered P σ → l.Heeds P m (least P m) σ s → l.Asks P m (least P m) L.writes σ s) :
    l.Fine P doors := by
  intro H σ s h free answered past told
  have old : l.past = l.state.sent := by unfold Leaf.past; rw [owed]
  have ⟨eqs,later,stand⟩ := lowered sane ok h (old.symm ▸ past)
  have stand := stand (by unfold Leaf.loops; rw [owed])
  have ⟨inp,find⟩ := method_input sane mem (h.path _ (route _ List.mem_cons_self))
    (h.path _ (route _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have ask := vc σ s h.wf h.valid h.path eqs free later (by unfold Leaf.Spends; rw [old]; exact past.spent) answered fun long => by
    unfold Package.entered at told
    rw [inp,ite_eq_right long,l.heard_split owed] at told
    simpa only [Spec.enter,find] using told
  by_cases short : lacks m (least P m) σ
  · unfold Leaf.Asks at ask
    unfold Leaf.Obeys Package.entered
    dsimp only at ask ⊢
    rw [inp,ite_eq_left short]
    cases k : l.kind <;> rw [k] at ask <;> dsimp only at ask ⊢
    · exact absurd short ask.1
    · exact ⟨.empty,0,_,.nil _,.inl .now,congrArg _ (ask.resolve_right fun x => x.1 short).2⟩
    · exact absurd short ask.1
  have enter : P.entered σ s = m.flow P.spec false s (ctx σ.base σ.frame) (called P m σ) := by
    unfold Package.entered
    rw [inp,ite_eq_right short]
    simp only [Spec.enter,find]
  have obeys := l.obeys owed enter.symm short past ask
  unfold Leaf.Obeys
  dsimp only
  cases k : l.kind <;> rw [k] at obeys <;> dsimp only at obeys ⊢
  · obtain ⟨r,flow,data,logs,state,backs⟩ := obeys
    refine ⟨r,flow,?_,logs,stand _ state (.of_proper (past.ends (h.holds sane) flow)),backs⟩
    rw [inp,ite_eq_right short]
    simp only [Abi.outputs,find,Option.map_some,Option.getD_some]; exact data
  · exact obeys
  · rw [inp,ite_eq_right short]
    exact obeys.imp_left fun obeys => ⟨obeys.1,by simp only [writes,find,Option.any_some,obeys.2]; rfl⟩

omit H in
/-- Without arguments nothing can be missing. -/
theorem lacks_none {m : Spec.Method} (inputs : m.inputs = []) : ¬ lacks m 0 σ := by
  rintro (h | h)
  · exact Nat.not_lt_zero _ h
  · rw [inputs] at h; cases h

/-- On these ways `receive` answers. -/
theorem way_plain {w : Way} {m : Spec.Method} (way : w = .receive m ∨ w = .other m ∧ P.spec.receiver = some m)
    (route : ∀ x ∈ w.route P.spec, x.holds σ) : Abi.input P.spec σ.frame.data = .plain := by
  unfold Abi.input
  split
  · rfl
  next full =>
  rcases way with rfl | ⟨rfl,rest⟩
  · have few := of_decide_eq_true ((brief_test true).mp (route (.test brief true) (List.mem_append_right _ (List.mem_singleton_self _))))
    have target : Abi.target P.spec σ.frame.data = none := by unfold Abi.target; exact ite_eq_left few
    rw [target]
    refine ite_eq_left (Classical.byContradiction fun r => full ?_)
    refine of_decide_eq_true ((empty_test true).mp (route _ (List.mem_append_left _ ?_)))
    rw [ite_eq_right r]; exact List.mem_singleton_self _
  · rw [no_target route,rest]; rfl

/-- Without arguments, `receive` runs. -/
theorem receive_input {m : Spec.Method} (mem : P.spec.receive = some m) (inputs : m.inputs = [])
    (inp : Abi.input P.spec σ.frame.data = .plain) :
      P.entered σ s = m.flow P.spec false s (ctx σ.base σ.frame) (called P m σ) := by
  have args : called P m σ = [] := by
    unfold called Abi.trim Abi.cuts; rw [inputs]; unfold Abi.received
    split <;> rfl
  unfold Package.entered
  rw [inp,args]
  simp only [Spec.enter,mem]

omit H in
theorem Leaf.fine_receive (sane : P.sane = true) {m : Spec.Method} (mem : P.spec.receive = some m)
    (inputs : m.inputs = []) (outputs : m.outputs = []) {L : Lowered} (ok : l.lower P P.room = .ok L)
    {doors : List Nat} (owed : l.owed = none)
    (plain : ∀ [Hash] (σ : Val), l.state.holds σ → Abi.input P.spec σ.frame.data = .plain)
    (vc : ∀ [Hash] (σ : Val) (s : Spec.State), σ.WF → Spec.Valid P.spec s → l.state.holds σ →
      L.Holds σ s → P.Free doors σ s → L.Later P σ s → l.Spends P σ → l.Answered P σ → l.Heeds P m 0 σ s → l.Asks P m 0 L.writes σ s) : l.Fine P doors := by
  intro H σ s h free answered past told
  have old : l.past = l.state.sent := by unfold Leaf.past; rw [owed]
  have ⟨eqs,later,stand⟩ := lowered sane ok h (old.symm ▸ past)
  have stand := stand (by unfold Leaf.loops; rw [owed])
  have inp := plain σ h.path
  have enter := receive_input (s := s) mem inputs inp
  have ask := vc σ s h.wf h.valid h.path eqs free later (by unfold Leaf.Spends; rw [old]; exact past.spent) answered fun _ => by
    rw [← enter,← l.heard_split owed]; exact told
  have obeys := l.obeys owed enter.symm (lacks_none inputs) past ask
  unfold Leaf.Obeys
  dsimp only
  cases k : l.kind <;> rw [k] at obeys <;> dsimp only at obeys ⊢
  · obtain ⟨r,flow,data,logs,state,backs⟩ := obeys
    exact ⟨r,flow,by rw [data,outputs,inp]; rfl,logs,stand _ state (.of_proper (past.ends (h.holds sane) flow)),backs⟩
  · exact obeys
  · rw [inp]
    exact obeys.imp_left fun obeys => ⟨obeys.1,by simp only [writes,mem,Option.isSome_some]⟩

/-- A call that leaves methods open, made by a method that the call has reached. -/
theorem Leaf.shows (owed : l.owed = some .window) {m : Spec.Method} {low : Nat} {rows : List Row} {f : Spec.Flow}
    (flow : m.flow P.spec false s (ctx σ.base σ.frame) (called P m σ) = f)
    (stand : ∀ t, Wrote P σ rows (l.tables σ s) t → Sized P t →
      Storage.Represents P.layout σ.asked (l.state.writes.over σ (σ.store l.state.epoch)) (P.cells t) σ.left)
    (good : f.Holds (Spec.Proper P.spec))
    (past : Past P σ f l.state.sent.tail) (ask : l.Offers P m low rows σ s) : l.Shows P σ f := by
  have old : l.past = l.state.sent.tail := by unfold Leaf.past; rw [owed]
  obtain ⟨_,ask⟩ := ask
  unfold Leaf.Shows
  rw [flow] at ask
  cases sent : l.state.sent with
  | nil => rw [sent] at ask; exact ask
  | cons x xs =>
    rw [sent] at ask past old
    dsimp only at ask ⊢
    obtain ⟨g,⟨q,t,k,follows,sends,valid,state,backs⟩,whole⟩ := ask.whole (old ▸ past)
    have came := whole _ _ follows
    rw [← List.map_append,← l.past_split,old] at came
    exact ⟨q,_,k,came,sends,valid,stand _ state (.of_proper (Past.ends past good came).1),backs⟩

omit H in
theorem Leaf.shows_method (sane : P.sane = true) {m : Spec.Method} (mem : m ∈ P.spec.methods)
    {L : Lowered} (ok : l.lower P P.room = .ok L) {doors : List Nat} (owed : l.owed = some .window)
    (route : ∀ x ∈ (Way.method m).route P.spec, x ∈ l.state.path)
    (vc : ∀ [Hash] (σ : Val) (s : Spec.State), σ.WF → Spec.Valid P.spec s → l.state.holds σ →
      L.Holds σ s → P.Free doors σ s → L.Later P σ s → l.Spends P σ → l.Offers P m (least P m) L.writes σ s) :
    l.Owes P doors .window := by
  intro H σ s h free
  dsimp only
  intro past
  have old : l.past = l.state.sent.tail := by unfold Leaf.past; rw [owed]
  have ⟨eqs,later,stand⟩ := lowered sane ok h (old.symm ▸ past)
  have ask := vc σ s h.wf h.valid h.path eqs free later (by unfold Leaf.Spends; rw [old]; exact past.spent)
  have ⟨inp,find⟩ := method_input sane mem (h.path _ (route _ List.mem_cons_self))
    (h.path _ (route _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  refine l.shows owed ?_ (stand (by unfold Leaf.loops; rw [owed])) (h.holds sane) past ask
  unfold Package.entered
  rw [inp,ite_eq_right ask.1]
  simp only [Spec.enter,find]

omit H in
theorem Leaf.shows_receive (sane : P.sane = true) {m : Spec.Method} (mem : P.spec.receive = some m)
    (inputs : m.inputs = []) {L : Lowered} (ok : l.lower P P.room = .ok L) {doors : List Nat} (owed : l.owed = some .window)
    (plain : ∀ [Hash] (σ : Val), l.state.holds σ → Abi.input P.spec σ.frame.data = .plain)
    (vc : ∀ [Hash] (σ : Val) (s : Spec.State), σ.WF → Spec.Valid P.spec s → l.state.holds σ →
      L.Holds σ s → P.Free doors σ s → L.Later P σ s → l.Spends P σ → l.Offers P m 0 L.writes σ s) :
    l.Owes P doors .window := by
  intro H σ s h free
  dsimp only
  intro past
  have old : l.past = l.state.sent.tail := by unfold Leaf.past; rw [owed]
  have ⟨eqs,later,stand⟩ := lowered sane ok h (old.symm ▸ past)
  have ask := vc σ s h.wf h.valid h.path eqs free later (by unfold Leaf.Spends; rw [old]; exact past.spent)
  have enter := receive_input (s := s) mem inputs (plain σ h.path)
  exact l.shows owed enter.symm (stand (by unfold Leaf.loops; rw [owed])) (h.holds sane) past ask

omit H in
/-- No method was selected, so the call must fail silently. -/
theorem Leaf.fine_other {w : Way} (closed : P.spec.receiver = none)
    (way : w.route P.spec = Way.unknown.route P.spec ∨ w.route P.spec = Way.brief.route P.spec)
    (route : ∀ x ∈ w.route P.spec, x ∈ l.state.path)
    (vc : l.kind = .reverted ∧ l.data = .parts []) {doors : List Nat} : l.Fine P doors := by
  intro H σ s h _ _ _ _
  obtain ⟨kind,data⟩ := vc
  · have fails : P.spec.enter s (ctx σ.base σ.frame) (Abi.input P.spec σ.frame.data) = .fail .empty := by
      unfold Abi.input
      have facts : ∀ x ∈ w.route P.spec, x.holds σ := fun x m => h.path x (route x m)
      split
      · next empty_ =>
        have : P.spec.receive = none := by
          cases some_ : P.spec.receive with
          | none => rfl
          | some m =>
            have mem : Fact.test empty false ∈ filled P.spec := by
              unfold filled; rw [some_]; exact List.mem_singleton_self _
            have : (Fact.test empty false).holds σ := by
              rcases way with e | e <;> refine facts _ (e ▸ ?_)
              · exact List.mem_append_right _ mem
              · exact List.mem_cons_of_mem _ mem
            exact absurd empty_ (of_decide_eq_false ((empty_test false).mp this))
        simp only [Spec.enter,this]
      rcases way with e | e
      · rw [e] at facts
        rw [no_target facts,closed]; rfl
      · have := h.path _ (route (.test brief true) (e ▸ List.mem_cons_self))
        have := of_decide_eq_true ((brief_test true).mp this)
        have : Abi.target P.spec σ.frame.data = Option.none := by
          unfold Abi.target; rw [ite_eq_left this]
        rw [this,closed]; rfl
    unfold Leaf.Obeys Package.entered
    dsimp only
    rw [kind,data]
    exact ⟨.empty,0,_,.nil _,.inl (by rw [fails]; exact .now),rfl⟩

omit H in
theorem Leaf.owes_of (sane : P.sane = true) {L : Lowered} (ok : l.lower P P.room = .ok L) {doors : List Nat} {g : Owed}
    (owed : l.owed = some g) (loops : l.loops = true)
    (vc : ∀ [Hash] (σ : Val) (s : Spec.State), σ.WF → Spec.Valid P.spec s → l.state.holds σ →
      L.Holds σ s → P.Free doors σ s → g.holds σ) : l.Owes P doors g := by
  intro H σ s h free
  have none_ : l.epochs = [] := by unfold Leaf.epochs; rw [ite_eq_left loops]
  have ⟨eqs,_⟩ := lower_holds sane h.toPlaced (fun _ e m => by rw [none_] at m; cases List.mem_singleton.mp m; exact h.fixed) (.of_proper h.proper) (fun e m => by rw [none_] at m; contradiction) ok
  have := vc σ s h.wf h.valid h.path eqs free
  cases g with
  | window => unfold Leaf.loops at loops; rw [owed] at loops; contradiction
  | start | round | bounds => exact this

end Exec
end Hence.Core
