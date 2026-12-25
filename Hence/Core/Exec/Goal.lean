import Hence.Core.Exec.Lower
import Hence.Core.Exec.Heard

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
  deriving Repr, DecidableEq

structure Row where
  table : String
  keys : List W
  value : W
  part : Piece := .whole
  deriving Repr, DecidableEq

/-- `same` rewrites a comparison of two slots into one of their keys. -/
structure Lowered where
  reads : List Read
  same : List (W × W)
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

/-- Storage reads and slot comparisons inside a term. -/
def W.parts : W → List W
  | .un _ a => a.parts
  | .bin .eq a b =>
    (if a.hashes || b.hashes || a.tagged || b.tagged then [.bin .eq a b] else []) ++ a.parts ++ b.parts
  | .bin _ a b | .cons a b => a.parts ++ b.parts
  | .mulmod a b m | .ite a b m => a.parts ++ b.parts ++ m.parts
  | .fetch _ a => a.parts
  | .sel e k => .sel e k :: k.parts
  | .tsel _ k | .hash k => k.parts
  | _ => []

def Mem.terms (m : Mem) : List W := m.filterMap fun c => match c.src with | .word w => some w | _ => none

def Leaf.terms (l : Leaf) : List W :=
  l.state.path.flatMap (fun | .test w _ => [w] | .name _ w => [w] | .law _ ws => ws | _ => []) ++
  l.state.writes.flatMap (fun (k,v) => [k,v]) ++
  l.state.logs.flatMap (fun g => g.topics ++ Mem.terms g.data) ++ Mem.terms l.data ++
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

def tableAt (P : Package) (c : Spot) : Option (String × Piece) :=
  (P.places.find? fun p => p.2.entry = c.entry ∧ p.2.field = c.field).map fun p => (p.1,p.2.part)

/-- The words from the storage and the names that a term is made of. The keys of such a word do not count. -/
def W.sources : W → List W
  | .sel e k => [.sel e k]
  | .var i => [.var i]
  | .un _ a | .fetch _ a | .hash a => a.sources
  | .bin _ a b | .cons a b => a.sources ++ b.sources
  | .mulmod a b m | .ite a b m => a.sources ++ b.sources ++ m.sources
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

section
variable (P : Package) (l : Leaf)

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
        match (spotOf P.layout (Leaf.sized es n k ++ l.state.path) l.state.asks k).bind (tableAt P) with
        | some (t,.whole) => match P.limit t with
          | some b => [.test (.bin .lt (.sel e k) (.lit b)) true]
          | none => []
        | _ => []
      else []
    | _ => []

/-- The cell of a slot. The names in the path and the types of the tables are only asked if the path does not say
enough about the keys. -/
def Leaf.cell (es : List Nat) (k : W) : Option Spot :=
  match spotOf P.layout l.state.path l.state.asks k with
  | some c => some c
  | none => spotOf P.layout (l.sized P es 4 k ++ (disjoined l.state.path ++ l.state.path)) l.state.asks k

def Leaf.spot (es : List Nat) (k : W) : Option (Spot × String × Piece) := do
  let c ← l.cell P es k
  return (c,← tableAt P c)

def Leaf.read (es : List Nat) (t : W) : Except String (Option Read) :=
  match t with
  | .sel e k =>
    if e ≠ 0 ∧ e ∉ l.epochs then .error s!"pc {l.state.pc}: a loop or a library needs storage after a call that left methods open" else
    match l.spot P es k with
    | some (c,name,part) => .ok (some ⟨t,name,c.keys,e,part⟩)
    | none => .error s!"pc {l.state.pc}: read outside the layout"
  | _ => .ok none

def Leaf.compare (es : List Nat) (t : W) : Option (W × W) :=
  match t with
  | .bin .eq a b => do
    let (c,_) ← l.spot P es a
    let (d,_) ← l.spot P es b
    return (t,if c.entry = d.entry ∧ c.field = d.field then keysEqual c.keys d.keys else .lit 0)
  | _ => none

def Leaf.row (es : List Nat) : W × W → Except String Row
  | (k,v) => match l.spot P es k with
    | some (c,name,part) => .ok ⟨name,c.keys,v,part⟩
    | none => .error s!"pc {l.state.pc}: write outside the layout"

/-- The tables that live in a slot of their own. -/
def _root_.Hence.Core.Package.words : List String :=
  P.places.filterMap fun (t,p) => match P.layout.entries[p.entry]? with
    | some (.scalar slots) =>
      if p.field < slots.length ∧ tableAt P ⟨p.entry,[],p.field⟩ = some (t,.whole) then some t else none
    | _ => none

def Leaf.lower : Except String Lowered := do
  let parts := (l.terms.flatMap W.parts).eraseDups
  let es := 0 :: l.epochs
  let reads ← parts.mapM (l.read P es)
  let writes ← l.state.writes.mapM (l.row P es)
  if l.state.epoch ≠ 0 ∧ l.state.epoch ∉ l.epochs ∧ l.loops = false then
    throw s!"pc {l.state.pc}: the tables at the end are unknown"
  return ⟨reads.filterMap id,parts.filterMap (l.compare P es),writes,P.words,l.epochs⟩
end

variable [H : Hash] {σ : Val} {P : Package} {l : Leaf} {s : Spec.State}

/-- The tables after the writes of a leaf, latest first. This is for tables whose values fit one word. -/
def post (σ : Val) (rows : List Row) (s : Spec.State) : Spec.State :=
  rows.foldr (fun r s t ks => if t = r.table ∧ ks = r.keys.map (W.den σ) then r.value.den σ else s t ks) s

/-- What the storage words say: a number for each part of a table. -/
abbrev Words := String → Piece → List Nat → Nat

def spread (s : Spec.State) : Words := fun t p ks => p.of (s t ks)

/-- The words after the writes of a leaf, latest first. -/
def written (σ : Val) (rows : List Row) (w : Words) : Words :=
  rows.foldr (fun r w t p ks => if (t = r.table ∧ p = r.part) ∧ ks = r.keys.map (W.den σ) then r.value.den σ else w t p ks) w

/-- The writes of a leaf turn the tables `s` into `t`, as far as storage shows them. -/
def Wrote (P : Package) (σ : Val) (rows : List Row) (s t : Spec.State) : Prop :=
  ∀ x ∈ P.places, ∀ ks, spread t x.1 x.2.part ks = written σ rows (spread s) x.1 x.2.part ks

/-- The storage that these words prescribe. -/
def _root_.Hence.Core.Package.hold (P : Package) (w : Words) (c : Storage.Cell) : Nat :=
  match P.places.find? (fun p => p.2.entry = c.entry ∧ p.2.field = c.field) with
  | some (t,p) => w t p.part c.keys
  | none => 0

omit H in
theorem hold_spread (s : Spec.State) : P.hold (spread s) = P.cells s := rfl

theorem Wrote.holds {rows : List Row} {t : Spec.State} (h : Wrote P σ rows s t) :
    P.hold (written σ rows (spread s)) = P.cells t := by
  rw [← hold_spread]
  funext c
  unfold Package.hold
  split
  · next find => exact (h _ (List.mem_of_find?_eq_some find) _).symm
  · rfl

/-- No table holds strings. -/
def plain (P : Package) (rows : List Row) : Bool :=
  rows.all (·.part = .whole) && P.places.all (·.2.part = .whole)

/-- Without strings the final tables are known as a whole. -/
theorem wrote_plain {rows : List Row} (h : plain P rows = true) : Wrote P σ rows s (post σ rows s) := by
  simp only [plain,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨whole,single⟩ := h
  intro x m ks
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

omit H in
theorem hold_at [Hash] {c : Spot} {t : String × Piece} (h : tableAt P c = some t) (w : Words) :
    P.hold w (c.cell σ) = w t.1 t.2 (c.keys.map (W.den σ)) := by
  simp only [tableAt,Option.map_eq_some_iff] at h
  obtain ⟨p,find,rfl⟩ := h
  have find : (P.places.find? fun p => p.2.entry = (c.cell σ).entry ∧ p.2.field = (c.cell σ).field) =
    some p := find
  unfold Package.hold
  rw [find]
  rfl

/-- Storage at entry, or after call `e`, represents these tables. -/
def Stored (P : Package) (σ : Val) (s : Spec.State) (e : Nat) : Prop :=
  Storage.Represents P.layout σ.asked (σ.store e) (P.cells (σ.tables s e)) σ.left

/-- Every entry is below the bound that its type gives. -/
def Sized (P : Package) (s : Spec.State) : Prop := ∀ t b, P.limit t = some b → ∀ ks, s t ks < b

omit H in
theorem Sized.of_typed (h : Spec.Typed P.spec.tables s) : Sized P s := by
  intro t b e ks
  simp only [Package.limit,Option.filter_eq_some_iff,Option.bind_eq_some_iff] at e
  obtain ⟨⟨u,find,bound⟩,_⟩ := e
  have name : u.name = t := by simpa using List.find?_some find
  have := h u (List.mem_of_find?_eq_some find) ks
  rw [name,Spec.Ty.has,bound] at this
  exact of_decide_eq_true this

omit H in
theorem Sized.empty : Sized P Spec.State.empty := by
  intro t b e ks
  simp only [Package.limit,Option.filter_eq_some_iff,decide_eq_true_eq] at e
  exact e.2.1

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

theorem Leaf.sized_holds (h : l.Placed P σ s) {es : List Nat} (known : Grounded P σ s es) (n : Nat) :
    ∀ w, ∀ f ∈ l.sized P es n w, f.holds σ := by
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
          have below : ∀ f ∈ ws.flatMap (l.sized P es n), f.holds σ := fun f m =>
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
        · next t place =>
          split at m
          · next b bound =>
            cases List.mem_singleton.mp m
            obtain ⟨c,spot,table⟩ := Option.bind_eq_some_iff.mp place
            have is := spotOf_is h.wf (holds_append (ih k) h.path) h.asks spot
            have value : (W.sel e k).den σ = σ.tables s e t (c.keys.map (W.den σ)) := by
              change _ = spread (σ.tables s e) t .whole _
              rw [← hold_at (σ := σ) table (spread (σ.tables s e)),W.den,← is.slot]
              exact (known e at_).1.read is.valid is.asked
            have low := (known e at_).2 t b bound (c.keys.map (W.den σ))
            have small : b < modulus := by
              simp only [Package.limit,Option.filter_eq_some_iff,decide_eq_true_eq] at bound
              exact bound.2.2
            change flag ((W.sel e k).den σ < b % modulus) ≠ 0
            rw [value,Nat.mod_eq_of_lt small]
            unfold flag; rw [ite_eq_left low]; decide
          · cases m
        · cases m
      · cases m
    · cases m

theorem Leaf.spot_is (h : l.Placed P σ s) {es : List Nat} (known : Grounded P σ s es) {k : W} {c : Spot} {t : String × Piece}
    (e : l.spot P es k = some (c,t)) : c.Is P.layout σ k ∧ tableAt P c = some t := by
  simp only [Leaf.spot,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at e
  obtain ⟨d,hd,u,hu,rfl,rfl⟩ := e
  refine ⟨?_,hu⟩
  unfold Leaf.cell at hd
  split at hd
  · next found => cases hd; exact spotOf_is h.wf h.path h.asks found
  · exact spotOf_is h.wf (holds_append (l.sized_holds h known 4 k) (holds_append (disjoined_holds h.path) h.path)) h.asks hd

theorem read_den (h : l.Placed P σ s) {es : List Nat} (known : Grounded P σ s es) {k : W} {c : Spot} {t : String × Piece} {n : Nat} (here : Stored P σ s n)
    (e : l.spot P es k = some (c,t)) : (W.sel n k).den σ = t.2.of (σ.tables s n t.1 (c.keys.map (W.den σ))) := by
  have ⟨i,at_⟩ := l.spot_is h known e
  change _ = spread (σ.tables s n) t.1 t.2 _
  rw [← hold_at (σ := σ) at_ (spread (σ.tables s n)),W.den,← i.slot]
  exact here.read i.valid i.asked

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
    (ok : l.compare P es t = some e) : e.1.den σ = e.2.den σ := by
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

omit H in
private theorem place_unique {ps : List (String × Place)} (nd : (ps.map fun p => (p.1,p.2.part)).Nodup)
    {p q : String × Place} (hp : p ∈ ps) (hq : q ∈ ps) (e : (p.1,p.2.part) = (q.1,q.2.part)) : p = q := by
  induction ps with
  | nil => cases hp
  | cons x xs ih =>
    simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and] at nd
    rcases List.mem_cons.mp hp with a | a <;> rcases List.mem_cons.mp hq with b | b
    · exact a.trans b.symm
    · exact absurd (a ▸ e.symm) (nd.1 q b)
    · exact absurd (b ▸ e) (nd.1 p a)
    · exact ih nd.2 a b

theorem hold_update (nd : (P.places.map fun p => (p.1,p.2.part)).Nodup) {c : Spot} {t : String × Piece}
    (h : tableAt P c = some t) (w : Words) (v : Nat) :
    Storage.update (P.hold w) (c.cell σ) v =
      P.hold (fun u p ks => if (u = t.1 ∧ p = t.2) ∧ ks = c.keys.map (W.den σ) then v else w u p ks) := by
  funext d
  unfold Storage.update
  simp only [tableAt,Option.map_eq_some_iff] at h
  obtain ⟨p,find,rfl⟩ := h
  by_cases e : d = c.cell σ
  · subst e
    have find : (P.places.find? fun p => p.2.entry = (c.cell σ).entry ∧ p.2.field = (c.cell σ).field) =
      some p := find
    rw [ite_eq_left rfl]
    unfold Package.hold
    rw [find]
    exact (ite_eq_left ⟨⟨rfl,rfl⟩,rfl⟩).symm
  · rw [ite_eq_right e]
    simp only [Package.hold]
    split
    · next u q find' =>
      refine (ite_eq_right fun hit => e ?_).symm
      have hp := List.mem_of_find?_eq_some find
      have hq := List.mem_of_find?_eq_some find'
      have := place_unique nd hq hp (Prod.ext hit.1.1 hit.1.2)
      subst this
      have a := List.find?_some find
      have b := List.find?_some find'
      simp only [decide_eq_true_eq] at a b
      obtain ⟨d1,d2,d3⟩ := d
      simp only [Spot.cell] at a b hit ⊢
      simp only [Storage.Cell.mk.injEq]
      exact ⟨b.1.symm.trans a.1,hit.2,b.2.symm.trans a.2⟩
    · rfl

theorem rows_stand (sane : P.sane = true) (h : l.Placed P σ s) {es : List Nat} (known : Grounded P σ s es)
    {ws : Writes} {rows : List Row} {n : Nat} (here : Stored P σ s n) (ok : ws.mapM (l.row P es) = .ok rows) :
    Storage.Represents P.layout σ.asked (ws.over σ (σ.store n)) (P.hold (written σ rows (spread (σ.tables s n)))) σ.left := by
  have sane' := sane
  simp only [Package.sane,Package.housed,Bool.and_eq_true,decide_eq_true_eq] at sane
  have names := sane.1.2.1.1
  induction ws generalizing rows with
  | nil => cases ok; exact here
  | cons w ws ih =>
    obtain ⟨k,v⟩ := w
    simp only [List.mapM_cons,bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · contradiction
    next row hr =>
    split at ok <;> cases ok
    next rest ht =>
    unfold Leaf.row at hr
    dsimp only at hr
    split at hr <;> cases hr
    next c t e =>
    have ⟨i,at_⟩ := l.spot_is h known e
    have base := ih ht
    have := base.write sane.1.1 h.safe i.valid i.asked (v.den σ)
    rw [i.slot,hold_update names at_] at this
    exact this

/-- The facts a condition may use besides the path. -/
structure Lowered.Holds (L : Lowered) (σ : Val) (s : Spec.State) : Prop where
  reads : ∀ r ∈ L.reads, r.term.den σ = r.part.of (σ.tables s r.epoch r.table (r.keys.map (W.den σ)))
  same : ∀ e ∈ L.same, e.1.den σ = e.2.den σ
  small : ∀ t ∈ L.words, s t [] < modulus
  later : ∀ e ∈ L.epochs, ∀ t ∈ L.words, σ.tables s e t [] < modulus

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
      have cell := hold_at (σ := σ) ok.2 (spread (σ.tables s n))
      have valid : P.layout.Valid ⟨p.entry,[],p.field⟩ := ⟨_,at_,rfl,ok.1⟩
      have here := Storage.Represents.read here valid (fun b hb => by
        unfold Storage.Layout.preimage at hb
        dsimp only at hb
        rw [at_] at hb; cases hb)
      have low := small.store n _ (Storage.Layout.slot_lt wf valid)
      change spread (σ.tables s n) (t,Piece.whole).1 (t,Piece.whole).2 (([] : List W).map (W.den σ)) < _
      rw [← cell]
      exact Nat.lt_of_le_of_lt (Nat.le_of_eq here.symm) low
    · cases e
  · cases e

/-- The tables that the path wrote to last. -/
def Leaf.tables (l : Leaf) (σ : Val) (s : Spec.State) : Spec.State := σ.tables s l.state.epoch

theorem lower_holds (sane : P.sane = true) (h : l.Placed P σ s) {L : Lowered}
    (typed : Sized P s) (after : ∀ e ∈ l.epochs, Stored P σ s e ∧ Sized P (σ.tables s e)) (ok : l.lower P = .ok L) : L.Holds σ s ∧ L.epochs = l.epochs ∧
      (l.loops = false → Storage.Represents P.layout σ.asked (l.state.writes.over σ (σ.store l.state.epoch))
        (P.hold (written σ L.writes (spread (l.tables σ s)))) σ.left) := by
  have first : Stored P σ s 0 := h.stands
  have all : Grounded P σ s (0 :: l.epochs) := fun e m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨first,typed⟩
    · exact after e m
  have known := fun e m => (after e m).1
  have wf : P.layout.WellFormed := by
    simp only [Package.sane,Bool.and_eq_true] at sane
    exact sane.1.1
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
  refine ⟨⟨fun r m => ?_,fun e m => ?_,fun t m => words_small (s := s) wf h.wf first m,
    fun e he t m => words_small wf h.wf (known e he) m⟩,rfl,fun once => rows_stand sane h all ?_ hw⟩
  · simp only [List.mem_filterMap,id_eq,exists_eq_right] at m
    obtain ⟨t,_,ht⟩ := mapM_mem hr m
    unfold Leaf.read at ht
    split at ht
    · split at ht
      · contradiction
      next fine =>
      split at ht <;> cases ht
      next n _ _ _ _ _ _ e =>
      refine read_den h all ?_ e
      by_cases z : n = 0
      · rw [z]; exact first
      · exact known n (Classical.not_not.mp fun no => fine ⟨z,no⟩)
    · cases ht
  · obtain ⟨t,_,ht⟩ := List.mem_filterMap.mp m
    exact compare_den sane h all ht
  · by_cases z : l.state.epoch = 0
    · rw [z]; exact first
    · exact known _ (Classical.not_not.mp fun no => fine ⟨z,no,once⟩)

/-- What the path says about the tables at its start. It leaves out every place that the layout does not know. -/
def Leaf.glimpse (P : Package) (l : Leaf) : Lowered :=
  let parts := (l.terms.flatMap W.parts).eraseDups
  let known (t : W) : Option Read := match l.read P [0] t with
    | .ok (some r) => if r.epoch = 0 then some r else none
    | _ => none
  ⟨parts.filterMap known,parts.filterMap (l.compare P [0]),[],P.words,[]⟩

theorem glimpse_holds (sane : P.sane = true) (h : l.Placed P σ s) (typed : Sized P s) : (l.glimpse P).Holds σ s := by
  have first : Stored P σ s 0 := h.stands
  have all : Grounded P σ s [0] := fun e m => by cases List.mem_singleton.mp m; exact ⟨first,typed⟩
  have wf : P.layout.WellFormed := by
    simp only [Package.sane,Bool.and_eq_true] at sane
    exact sane.1.1
  refine ⟨fun r m => ?_,fun e m => ?_,fun t m => words_small (s := s) wf h.wf first m,nofun⟩
  · obtain ⟨t,_,ht⟩ := List.mem_filterMap.mp m
    split at ht
    · next r' e =>
      split at ht <;> cases ht
      next z =>
      unfold Leaf.read at e
      split at e
      · split at e
        · contradiction
        split at e <;> cases e
        next at_ =>
        dsimp only at z
        subst z
        exact read_den h all first at_
      · cases e
    · cases ht
  · obtain ⟨t,_,ht⟩ := List.mem_filterMap.mp m
    exact compare_den sane h all ht

/-! ### Conditions of one method -/

/-- The call as the specification sees it. -/
def called (m : Spec.Method) (σ : Val) : List Nat :=
  Abi.received m.inputs (σ.frame.data.drop 4) (Abi.head σ.frame.data (Abi.words m.inputs))

/-- The least calldata of a method that has a selector. -/
def least (m : Spec.Method) : Nat := 4+32*Abi.words m.inputs

/-- The calldata has fewer than `n` bytes, or a string that does not lie inside of it. -/
def lacks (m : Spec.Method) (n : Nat) (σ : Val) : Prop :=
  σ.frame.data.length < n ∨
    Abi.lies m.inputs (σ.frame.data.drop 4) (Abi.head σ.frame.data (Abi.words m.inputs)) = false

instance (m : Spec.Method) (n : Nat) (σ : Val) : Decidable (lacks m n σ) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- What is known about the answers on a path of this method. Shorter calldata fails before any call. -/
def Leaf.Heeds (P : Package) (m : Spec.Method) (low : Nat) (l : Leaf) (σ : Val) (s : Spec.State) : Prop :=
  ¬ lacks m low σ → Sincere P.says (m.flow P.spec false s (ctx σ.base σ.frame) (called m σ))
    (l.before.map (·.heard σ) ++ l.since.map (·.heard σ))

/-- Once the specification has come through these calls, the claim holds of what
remains of it. That it came so far was shown when the last of them began. -/
def Passed (p : Core.Spec) (cs : List Heard) (Q : Spec.Flow → Prop) (f : Spec.Flow) : Prop :=
  ∀ g, Follows f cs g → Stays p f cs → Q g

/-- The condition of one leaf of one method that needs `low` bytes of calldata. -/
def Leaf.Asks (P : Package) (m : Spec.Method) (low : Nat) (l : Leaf) (rows : List Row) (σ : Val)
    (s : Spec.State) : Prop :=
  let flow := m.flow P.spec false s (ctx σ.base σ.frame) (called m σ)
  let old := l.before.map (·.heard σ)
  let new := l.since.map (·.heard σ)
  match l.kind with
  | .fault => ¬ lacks m low σ ∧ σ.frame.readOnly = true ∧ m.view = false
  | .reverted => (lacks m low σ ∧ l.data.den σ = []) ∨
      (¬ lacks m low σ ∧ Passed P.spec old (fun f => ∃ why n g, Follows f (new.take n) g ∧ g.Fails why ∧
        l.data.den σ = Abi.failure P.spec why) flow)
  | .returned => ¬ lacks m low σ ∧ Passed P.spec old (fun f => ∃ r, Follows f new (.done r) ∧
      l.data.den σ = Abi.encode m.outputs r.values ∧
      logged σ l.calls ++ l.state.logs.reverse.map (SLog.den σ) = r.logs.map (Abi.log P.spec σ.frame.owner.val) ∧
      Wrote P σ rows (l.tables σ s) r.state) flow

/-- The condition of a call that leaves methods open. Others see the tables that the
specification commits before it, and these are the ones that the code has written. -/
def Leaf.Offers (P : Package) (m : Spec.Method) (low : Nat) (l : Leaf) (rows : List Row) (σ : Val)
    (s : Spec.State) : Prop :=
  ¬ lacks m low σ ∧ match l.state.sent with
  | [] => False
  | x :: _ => Passed P.spec (l.before.map (·.heard σ)) (fun f => ∃ q t k,
      Follows f (l.since.map (·.heard σ)) (.call q (some ⟨t,x.during⟩) k) ∧
      Abi.sent q = some (x.asks σ) ∧ Spec.Valid P.spec t ∧ Wrote P σ rows (l.tables σ s) t)
      (m.flow P.spec false s (ctx σ.base σ.frame) (called m σ))

/-- What the calls that are over leave for a condition. -/
theorem past_known {f : Spec.Flow} (past : Past P σ f l.past) :
    ∀ e ∈ l.epochs, e ≠ 0 → Stored P σ s e ∧ Spec.Valid P.spec (σ.tables s e) := by
  intro e m nz
  unfold Leaf.epochs at m
  split at m
  · contradiction
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp m
  obtain ⟨mem,some_⟩ := List.mem_filter.mp mem
  have := past.known x mem (by simpa using some_)
  unfold Stored Val.tables
  rw [ite_eq_right nz]
  exact this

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
      if lacks m (least m) σ then .invalid else .method m.canonical (called m σ)) ∧
    P.spec.methods.find? (·.canonical == m.canonical) = some m := by
  simp only [Package.sane,Abi.static,Bool.and_eq_true,decide_eq_true_eq] at sane
  have sel := of_decide_eq_true ((selector_test (methodID_lt _) true).mp sel)
  have big := of_decide_eq_false ((brief_test false).mp big)
  have find := find_unique (fun m => methodID m.canonical) sane.2.1.2 mem
    (fun x => decide (methodID x.canonical = read 4 σ.frame.data)) (by simp [sel])
  refine ⟨?_,find_unique (·.canonical) sane.2.2 mem _ (by simp)⟩
  unfold Abi.input Abi.target
  rw [ite_eq_right (by intro e; rw [e] at big; exact big (by decide)),ite_eq_right big,find]
  rfl

/-- Everything that a condition may use. -/
theorem lowered (sane : P.sane = true) {L : Lowered} (ok : l.lower P = .ok L) (h : l.Assumes P σ s) {f : Spec.Flow}
    (past : Past P σ f l.past) : L.Holds σ s ∧ L.Later P σ s ∧
      (l.loops = false → Storage.Represents P.layout σ.asked (l.state.writes.over σ (σ.store l.state.epoch))
        (P.hold (written σ L.writes (spread (l.tables σ s)))) σ.left) := by
  have first : Stored P σ s 0 := h.stands
  have known := past_known (s := s) past
  have ⟨eqs,same,stand⟩ := lower_holds sane h.toPlaced (.of_typed h.valid.1) (fun e m => by
    by_cases z : e = 0
    · rw [z]; exact ⟨first,.of_typed h.valid.1⟩
    · exact ⟨(known e m z).1,.of_typed (known e m z).2.1⟩) ok
  refine ⟨eqs,fun e m => ?_,stand⟩
  by_cases z : e = 0
  · rw [z]; exact h.valid
  · exact (known e (same ▸ m) z).2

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
    (flow : m.flow P.spec false s (ctx σ.base σ.frame) (called m σ) = f) (long : ¬ lacks m low σ)
    (past : Past P σ f l.state.sent) (ask : l.Asks P m low rows σ s) :
    match l.kind with
    | .fault => σ.frame.readOnly = true ∧ m.view = false
    | .reverted => ∃ why n g, Follows f ((l.heard σ).take n) g ∧ g.Fails why ∧
        l.data.den σ = Abi.failure P.spec why
    | .returned => ∃ r, Follows f (l.heard σ) (.done r) ∧ l.data.den σ = Abi.encode m.outputs r.values ∧
        logged σ l.calls ++ l.state.logs.reverse.map (SLog.den σ) = r.logs.map (Abi.log P.spec σ.frame.owner.val) ∧
        Wrote P σ rows (l.tables σ s) r.state := by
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
  · exact ask.2

omit H in
theorem Leaf.fine_method (sane : P.sane = true) {m : Spec.Method} (mem : m ∈ P.spec.methods)
    {L : Lowered} (ok : l.lower P = .ok L) {doors : List Nat} (owed : l.owed = none)
    (route : ∀ x ∈ (Way.method m).route P.spec, x ∈ l.state.path)
    (vc : ∀ [Hash] (σ : Val) (s : Spec.State), σ.WF → Spec.Valid P.spec s → l.state.holds σ →
      L.Holds σ s → P.Free doors σ s → L.Later P σ s → l.Answered P σ → l.Heeds P m (least m) σ s → l.Asks P m (least m) L.writes σ s) :
    l.Fine P doors := by
  intro H σ s h free answered past told
  have old : l.past = l.state.sent := by unfold Leaf.past; rw [owed]
  have ⟨eqs,later,stand⟩ := lowered sane ok h (old.symm ▸ past)
  have stand := stand (by unfold Leaf.loops; rw [owed])
  have ⟨inp,find⟩ := method_input sane mem (h.path _ (route _ List.mem_cons_self))
    (h.path _ (route _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have ask := vc σ s h.wf h.valid h.path eqs free later answered fun long => by
    unfold Package.entered at told
    rw [inp,ite_eq_right long,l.heard_split owed] at told
    simpa only [Spec.enter,find] using told
  by_cases short : lacks m (least m) σ
  · unfold Leaf.Asks at ask
    unfold Leaf.Obeys Package.entered
    dsimp only at ask ⊢
    rw [inp,ite_eq_left short]
    cases k : l.kind <;> rw [k] at ask <;> dsimp only at ask ⊢
    · exact absurd short ask.1
    · exact ⟨.empty,0,_,.nil _,.now,(ask.resolve_right fun x => x.1 short).2⟩
    · exact absurd short ask.1
  have enter : P.entered σ s = m.flow P.spec false s (ctx σ.base σ.frame) (called m σ) := by
    unfold Package.entered
    rw [inp,ite_eq_right short]
    simp only [Spec.enter,find]
  have obeys := l.obeys owed enter.symm short past ask
  unfold Leaf.Obeys
  dsimp only
  cases k : l.kind <;> rw [k] at obeys <;> dsimp only at obeys ⊢
  · obtain ⟨r,flow,data,logs,state⟩ := obeys
    refine ⟨r,flow,?_,logs,by rw [← state.holds]; exact stand⟩
    rw [inp,ite_eq_right short]
    simp only [Abi.outputs,find,Option.map_some,Option.getD_some]; exact data
  · exact obeys
  · rw [inp,ite_eq_right short]
    exact ⟨obeys.1,by simp only [writes,find,Option.any_some,obeys.2]; rfl⟩

omit H in
/-- Without arguments nothing can be missing. -/
theorem lacks_none {m : Spec.Method} (inputs : m.inputs = []) : ¬ lacks m 0 σ := by
  rintro (h | h)
  · exact Nat.not_lt_zero _ h
  · rw [inputs] at h; cases h

/-- Empty calldata selects `receive`. -/
theorem receive_input {m : Spec.Method} (mem : P.spec.receive = some m) (inputs : m.inputs = [])
    (none_ : (Fact.test empty true).holds σ) : Abi.input P.spec σ.frame.data = .plain ∧
      P.entered σ s = m.flow P.spec false s (ctx σ.base σ.frame) (called m σ) := by
  have none_ := of_decide_eq_true ((empty_test true).mp none_)
  have inp : Abi.input P.spec σ.frame.data = .plain := by unfold Abi.input; rw [ite_eq_left none_]
  have args : called m σ = [] := by unfold called; rw [inputs]; unfold Abi.received; rfl
  refine ⟨inp,?_⟩
  unfold Package.entered
  rw [inp,args]
  simp only [Spec.enter,mem]

omit H in
theorem Leaf.fine_receive (sane : P.sane = true) {m : Spec.Method} (mem : P.spec.receive = some m)
    (inputs : m.inputs = []) (outputs : m.outputs = []) {L : Lowered} (ok : l.lower P = .ok L)
    {doors : List Nat} (owed : l.owed = none)
    (route : ∀ x ∈ (Way.receive m).route P.spec, x ∈ l.state.path)
    (vc : ∀ [Hash] (σ : Val) (s : Spec.State), σ.WF → Spec.Valid P.spec s → l.state.holds σ →
      L.Holds σ s → P.Free doors σ s → L.Later P σ s → l.Answered P σ → l.Heeds P m 0 σ s → l.Asks P m 0 L.writes σ s) : l.Fine P doors := by
  intro H σ s h free answered past told
  have old : l.past = l.state.sent := by unfold Leaf.past; rw [owed]
  have ⟨eqs,later,stand⟩ := lowered sane ok h (old.symm ▸ past)
  have stand := stand (by unfold Leaf.loops; rw [owed])
  have ⟨inp,enter⟩ := receive_input (s := s) mem inputs (h.path _ (route _ List.mem_cons_self))
  have ask := vc σ s h.wf h.valid h.path eqs free later answered fun _ => by
    rw [← enter,← l.heard_split owed]; exact told
  have obeys := l.obeys owed enter.symm (lacks_none inputs) past ask
  unfold Leaf.Obeys
  dsimp only
  cases k : l.kind <;> rw [k] at obeys <;> dsimp only at obeys ⊢
  · obtain ⟨r,flow,data,logs,state⟩ := obeys
    exact ⟨r,flow,by rw [data,outputs,inp]; rfl,logs,by rw [← state.holds]; exact stand⟩
  · exact obeys
  · rw [inp]
    exact ⟨obeys.1,by simp only [writes,mem,Option.isSome_some]⟩

/-- A call that leaves methods open, made by a method that the call has reached. -/
theorem Leaf.shows (owed : l.owed = some .window) {m : Spec.Method} {low : Nat} {rows : List Row} {f : Spec.Flow}
    (flow : m.flow P.spec false s (ctx σ.base σ.frame) (called m σ) = f)
    (stand : Storage.Represents P.layout σ.asked (l.state.writes.over σ (σ.store l.state.epoch))
      (P.hold (written σ rows (spread (l.tables σ s)))) σ.left)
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
    obtain ⟨g,⟨q,t,k,follows,sends,valid,state⟩,whole⟩ := ask.whole (old ▸ past)
    refine ⟨q,_,k,?_,sends,valid,state.holds ▸ stand⟩
    have := whole _ _ follows
    rw [← List.map_append,← l.past_split,old] at this
    exact this

omit H in
theorem Leaf.shows_method (sane : P.sane = true) {m : Spec.Method} (mem : m ∈ P.spec.methods)
    {L : Lowered} (ok : l.lower P = .ok L) {doors : List Nat} (owed : l.owed = some .window)
    (route : ∀ x ∈ (Way.method m).route P.spec, x ∈ l.state.path)
    (vc : ∀ [Hash] (σ : Val) (s : Spec.State), σ.WF → Spec.Valid P.spec s → l.state.holds σ →
      L.Holds σ s → P.Free doors σ s → L.Later P σ s → l.Offers P m (least m) L.writes σ s) :
    l.Owes P doors .window := by
  intro H σ s h free
  dsimp only
  intro past
  have old : l.past = l.state.sent.tail := by unfold Leaf.past; rw [owed]
  have ⟨eqs,later,stand⟩ := lowered sane ok h (old.symm ▸ past)
  have ask := vc σ s h.wf h.valid h.path eqs free later
  have ⟨inp,find⟩ := method_input sane mem (h.path _ (route _ List.mem_cons_self))
    (h.path _ (route _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  refine l.shows owed ?_ (stand (by unfold Leaf.loops; rw [owed])) past ask
  unfold Package.entered
  rw [inp,ite_eq_right ask.1]
  simp only [Spec.enter,find]

omit H in
theorem Leaf.shows_receive (sane : P.sane = true) {m : Spec.Method} (mem : P.spec.receive = some m)
    (inputs : m.inputs = []) {L : Lowered} (ok : l.lower P = .ok L) {doors : List Nat} (owed : l.owed = some .window)
    (route : ∀ x ∈ (Way.receive m).route P.spec, x ∈ l.state.path)
    (vc : ∀ [Hash] (σ : Val) (s : Spec.State), σ.WF → Spec.Valid P.spec s → l.state.holds σ →
      L.Holds σ s → P.Free doors σ s → L.Later P σ s → l.Offers P m 0 L.writes σ s) :
    l.Owes P doors .window := by
  intro H σ s h free
  dsimp only
  intro past
  have old : l.past = l.state.sent.tail := by unfold Leaf.past; rw [owed]
  have ⟨eqs,later,stand⟩ := lowered sane ok h (old.symm ▸ past)
  have ask := vc σ s h.wf h.valid h.path eqs free later
  have ⟨_,enter⟩ := receive_input (s := s) mem inputs (h.path _ (route _ List.mem_cons_self))
  exact l.shows owed enter.symm (stand (by unfold Leaf.loops; rw [owed])) past ask

omit H in
/-- No method was selected, so the call must fail silently. -/
theorem Leaf.fine_other {w : Way}
    (way : w.route P.spec = Way.unknown.route P.spec ∨ w.route P.spec = Way.brief.route P.spec)
    (route : ∀ x ∈ w.route P.spec, x ∈ l.state.path)
    (vc : l.kind = .reverted ∧ l.data = []) {doors : List Nat} : l.Fine P doors := by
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
        have : Abi.target P.spec σ.frame.data = Option.none := by
          unfold Abi.target
          split
          · rfl
          refine List.find?_eq_none.mpr fun m mem => ?_
          have := facts (.test (isSelector (methodID m.canonical)) false)
            (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun m => Fact.test
              (isSelector (methodID (Spec.Method.canonical m))) false) mem)))
          have := of_decide_eq_false ((selector_test (methodID_lt _) false).mp this)
          simpa using this
        rw [this]; rfl
      · have := h.path _ (route (.test brief true) (e ▸ List.mem_cons_self))
        have := of_decide_eq_true ((brief_test true).mp this)
        have : Abi.target P.spec σ.frame.data = Option.none := by
          unfold Abi.target; rw [ite_eq_left this]
        rw [this]; rfl
    unfold Leaf.Obeys Package.entered
    dsimp only
    rw [kind,data]
    exact ⟨.empty,0,_,.nil _,by rw [fails]; exact .now,rfl⟩

omit H in
theorem Leaf.owes_of (sane : P.sane = true) {L : Lowered} (ok : l.lower P = .ok L) {doors : List Nat} {g : Owed}
    (owed : l.owed = some g) (loops : l.loops = true)
    (vc : ∀ [Hash] (σ : Val) (s : Spec.State), σ.WF → Spec.Valid P.spec s → l.state.holds σ →
      L.Holds σ s → P.Free doors σ s → g.holds σ) : l.Owes P doors g := by
  intro H σ s h free
  have none_ : l.epochs = [] := by unfold Leaf.epochs; rw [ite_eq_left loops]
  have ⟨eqs,_⟩ := lower_holds sane h.toPlaced (.of_typed h.valid.1) (fun e m => by rw [none_] at m; contradiction) ok
  have := vc σ s h.wf h.valid h.path eqs free
  cases g with
  | window => unfold Leaf.loops at loops; rw [owed] at loops; contradiction
  | start | round | bounds => exact this

end Exec
end Hence.Core
