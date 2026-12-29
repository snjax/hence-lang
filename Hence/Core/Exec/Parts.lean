import Hence.Core.Exec.Placed
import Hence.Core.Exec.Text
import Hence.Core.Spec.Keyed

/-! One word of the storage can hold several values. Each has bits of its own, so every one can be found in the word. -/
namespace Hence.Core
open EVM

namespace Exec

/-- What the storage words say: a number for each part of a table. -/
abbrev Words := String → Piece → List Nat → Nat

def spread (s : Spec.State) : Words := fun t p ks => p.at ks (s t (p.keys ks))

end Exec

variable {P : Package}

/-- The storage that these words prescribe. -/
def Package.hold (P : Package) (w : Exec.Words) (c : Storage.Cell) : Nat :=
  (P.among c.entry c.field).foldr (fun (t,p) n => w t p.part c.keys <<< p.shift ||| n) 0

theorem hold_spread (s : Spec.State) : P.hold (Exec.spread s) = P.cells s := rfl

/-- An ordinary part is a function of the entry with the keys of the cell. -/
theorem spread_of (s : Spec.State) (t : String) {p : Piece} (h : p.plain = true) (ks : List Nat) :
    Exec.spread s t p ks = p.of (s t ks) := by
  cases p <;> first | rfl | contradiction

theorem Package.among_iff {x : String × Place} {e f : Nat} :
    x ∈ P.among e f ↔ x ∈ P.places ∧ x.2.entry = e ∧ x.2.field = f := by
  simp [Package.among]

/-- If no two places have the same word, every one is alone. -/
theorem Package.among_one (own : (P.places.map fun p => (p.2.entry,p.2.field)).Nodup) {x : String × Place} {e f : Nat}
    (mem : x ∈ P.places) (here : x.2.entry = e ∧ x.2.field = f) : P.among e f = [x] := by
  unfold Package.among
  generalize P.places = l at own mem
  induction l with
  | nil => cases mem
  | cons y l ih =>
    simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and] at own
    rcases List.mem_cons.mp mem with rfl | m
    · rw [List.filter_cons_of_pos (by simpa using here)]
      refine congrArg _ (List.filter_eq_nil_iff.mpr fun z mz no => own.1 z mz ?_)
      have no := by simpa using no
      rw [no.1,no.2,here.1,here.2]
    · rw [List.filter_cons_of_neg fun no => own.1 x m (by
        have no := by simpa using no
        rw [no.1,no.2,here.1,here.2])]
      exact ih own.2 m

theorem or_bits {α : Type} (g : α → Nat) (xs : List α) (i : Nat) :
    (xs.foldr (fun x n => g x ||| n) 0).testBit i = xs.any fun x => (g x).testBit i := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.foldr_cons,Nat.testBit_or,ih,List.any_cons]

theorem or_congr {α : Type} {f g : α → Nat} {xs : List α} (h : ∀ x ∈ xs, f x = g x) :
    xs.foldr (fun x n => f x ||| n) 0 = xs.foldr (fun x n => g x ||| n) 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldr_cons,List.foldr_cons,h x List.mem_cons_self,ih fun y m => h y (List.mem_cons_of_mem _ m)]

theorem or_zero {α : Type} {f : α → Nat} {xs : List α} (h : ∀ x ∈ xs, f x = 0) : xs.foldr (fun x n => f x ||| n) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons,h x List.mem_cons_self,ih fun y m => h y (List.mem_cons_of_mem _ m),Nat.or_zero]

/-- A word is zero if all values that live there are. -/
theorem Package.cells_zero {s : Spec.State} {c : Storage.Cell}
    (h : ∀ x ∈ P.among c.entry c.field, s x.1 (x.2.part.keys c.keys) = 0) : P.cells s c = 0 :=
  or_zero (f := fun x : String × Place => x.2.part.at c.keys (s x.1 (x.2.part.keys c.keys)) <<< x.2.shift) fun x m => by
    rw [h x m,Piece.at_zero,Nat.zero_shiftLeft]

theorem Package.hold_bit (w : Exec.Words) (c : Storage.Cell) (i : Nat) :
    (P.hold w c).testBit i = (P.among c.entry c.field).any fun x => (w x.1 x.2.part c.keys <<< x.2.shift).testBit i :=
  or_bits (fun x : String × Place => w x.1 x.2.part c.keys <<< x.2.shift) _ _

theorem Package.hold_part {w : Exec.Words} {c : Storage.Cell} {x : String × Place} (hx : x ∈ P.among c.entry c.field) :
    w x.1 x.2.part c.keys <<< x.2.shift ≤ P.hold w c := by
  unfold Package.hold
  generalize P.among c.entry c.field = l at hx
  induction l with
  | nil => cases hx
  | cons y l ih =>
    rcases List.mem_cons.mp hx with rfl | m
    · exact Nat.left_le_or
    · exact Nat.le_trans (ih m) Nat.right_le_or

/-- The places do not overlap, and each ends within its word. -/
structure Package.Parted (P : Package) : Prop where
  names : (P.places.map fun p => (p.1,p.2.part)).Nodup
  apart : P.places.Pairwise (P.apart · ·)
  within : ∀ x ∈ P.places, x.2.shift + P.room x.1 x.2 ≤ 256

theorem Package.housed_parted (ok : P.housed = true) : P.Parted := by
  simp only [Package.housed,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  exact ⟨ok.1.1,ok.1.2.1,ok.1.2.2⟩

theorem Package.apart_symm {x y : String × Place} (h : P.apart x y = true) : P.apart y x = true := by
  simp only [Package.apart,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,beq_iff_eq,ne_eq] at h ⊢
  rcases h with (h | h) | ⟨h,k⟩
  · exact .inl (.inl (Ne.symm h))
  · exact .inl (.inr (Ne.symm h))
  · exact .inr ⟨h.symm,k.symm⟩

theorem pairwise_two {α : Type} {R : α → α → Prop} (symm : ∀ {a b}, R a b → R b a) {l : List α} (h : l.Pairwise R) {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (ne : x ≠ y) : R x y := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hy
  rw [List.pairwise_iff_getElem] at h
  rcases Nat.lt_trichotomy i j with lt | e | lt
  · exact h i j hi hj lt
  · subst e; exact absurd rfl ne
  · exact symm (h j i hj hi lt)

theorem Package.Parted.two (h : P.Parted) {x y : String × Place} (hx : x ∈ P.places) (hy : y ∈ P.places) (ne : x ≠ y) :
    P.apart x y = true :=
  pairwise_two (R := (P.apart · · = true)) P.apart_symm h.apart hx hy ne

theorem nodup_same {α β : Type} {f : α → β} {l : List α} (own : (l.map f).Nodup) {x y : α} (hx : x ∈ l) (hy : y ∈ l)
    (e : f x = f y) : x = y := by
  induction l with
  | nil => cases hx
  | cons z l ih =>
    simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and] at own
    rcases List.mem_cons.mp hx with rfl | h <;> rcases List.mem_cons.mp hy with rfl | h'
    · rfl
    · exact absurd e.symm (own.1 _ h')
    · exact absurd e (own.1 _ h)
    · exact ih own.2 h h'

/-- Two places of one word share no bit. -/
theorem Package.Parted.bits (h : P.Parted) {x y : String × Place} {e f : Nat} (hx : x ∈ P.among e f) (hy : y ∈ P.among e f)
    (ne : x ≠ y) : x.2.shift + P.room x.1 x.2 ≤ y.2.shift ∨ y.2.shift + P.room y.1 y.2 ≤ x.2.shift := by
  obtain ⟨mx,ex,fx⟩ := among_iff.mp hx
  obtain ⟨my,ey,fy⟩ := among_iff.mp hy
  have := h.two mx my ne
  simp only [Package.apart,ex,ey,fx,fy,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at this
  exact this.2

/-- The tables of one word have the same keys. -/
theorem Package.Parted.ranges (h : P.Parted) {x y : String × Place} {e f : Nat} (hx : x ∈ P.among e f) (hy : y ∈ P.among e f)
    (ne : x ≠ y) : P.ranges x.1 = P.ranges y.1 := by
  obtain ⟨mx,ex,fx⟩ := among_iff.mp hx
  obtain ⟨my,ey,fy⟩ := among_iff.mp hy
  have := h.two mx my ne
  simp only [Package.apart,ex,ey,fx,fy,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at this
  exact this.1

theorem Package.room_pos (T : String) (p : Place) : 0 < P.room T p := by
  unfold Package.room
  split
  · decide
  · split
    · next h => exact of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1
    · decide
  · split
    · next t _ => cases t.limit P.spec with
      | none => decide
      | some b => exact Nat.succ_pos _
    · decide
  · decide

/-- Each value fits the bits of its place. -/
def Package.Fitting (P : Package) (w : Exec.Words) (c : Storage.Cell) : Prop :=
  ∀ x ∈ P.among c.entry c.field, w x.1 x.2.part c.keys < 2^P.room x.1 x.2

/-- The bits of a place are those of its value. -/
theorem Package.Parted.value_bit (h : P.Parted) {w : Exec.Words} {c : Storage.Cell} (fit : P.Fitting w c) {x : String × Place}
    (hx : x ∈ P.among c.entry c.field) {i : Nat} (small : i < P.room x.1 x.2) :
    (P.hold w c).testBit (x.2.shift + i) = (w x.1 x.2.part c.keys).testBit i := by
  rw [P.hold_bit,Bool.eq_iff_iff,List.any_eq_true]
  constructor
  · rintro ⟨y,hy,on⟩
    by_cases e : y = x
    · subst e
      rwa [Nat.testBit_shiftLeft,Nat.add_sub_cancel_left,decide_eq_true (Nat.le_add_right _ _),Bool.true_and] at on
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at on
    have inside : x.2.shift + i - y.2.shift < P.room y.1 y.2 := by
      apply Classical.byContradiction
      intro far
      have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (fit y hy) (Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp far)))
      rw [this] at on
      exact absurd on.2 (by decide)
    rcases h.bits hx hy (Ne.symm e) with far | far <;> omega
  · intro on
    refine ⟨x,hx,?_⟩
    rwa [Nat.testBit_shiftLeft,Nat.add_sub_cancel_left,decide_eq_true (Nat.le_add_right _ _),Bool.true_and]

/-- A bit outside of all places is zero. -/
theorem Package.gap_bit {w : Exec.Words} {c : Storage.Cell} (fit : P.Fitting w c) {i : Nat}
    (out : ∀ x ∈ P.among c.entry c.field, i < x.2.shift ∨ x.2.shift + P.room x.1 x.2 ≤ i) : (P.hold w c).testBit i = false := by
  rw [P.hold_bit,List.any_eq_false]
  intro x hx on
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at on
  have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (fit x hx) (Nat.pow_le_pow_right (by decide)
    (show P.room x.1 x.2 ≤ i - x.2.shift by rcases out x hx with h | h <;> omega)))
  rw [this] at on
  exact absurd on.2 (by decide)

/-- Every value can be cut out of its word. -/
theorem Package.Parted.value (h : P.Parted) {w : Exec.Words} {c : Storage.Cell} (fit : P.Fitting w c) {x : String × Place}
    (hx : x ∈ P.among c.entry c.field) : w x.1 x.2.part c.keys = P.hold w c >>> x.2.shift % 2^P.room x.1 x.2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases small : i < P.room x.1 x.2
  · rw [h.value_bit fit hx small,decide_eq_true small,Bool.true_and]
  · rw [decide_eq_false small,Bool.false_and]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (fit x hx) (Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp small)))

/-- A value with a word of its own. -/
theorem Package.hold_alone {w : Exec.Words} {c : Storage.Cell} {x : String × Place} (one : P.among c.entry c.field = [x])
    (low : x.2.shift = 0) : P.hold w c = w x.1 x.2.part c.keys := by
  unfold Package.hold
  rw [one,List.foldr_cons,List.foldr_nil]
  dsimp only
  rw [Nat.or_zero,low,Nat.shiftLeft_zero]

theorem Package.hold_none {w : Exec.Words} {c : Storage.Cell} (none_ : P.among c.entry c.field = []) : P.hold w c = 0 := by
  unfold Package.hold; rw [none_]; rfl

/-- A place that takes the whole word is alone there. -/
theorem Package.Parted.alone (h : P.Parted) {x : String × Place} {e f : Nat} (hx : x ∈ P.among e f)
    (wide : 256 ≤ P.room x.1 x.2) : P.among e f = [x] ∧ x.2.shift = 0 := by
  have ends := h.within x (among_iff.mp hx).1
  refine ⟨?_,by omega⟩
  have only : ∀ y ∈ P.among e f, y = x := fun y hy => Classical.byContradiction fun ne => by
    have := h.within y (among_iff.mp hy).1
    have := P.room_pos y.1 y.2
    rcases h.bits hx hy (Ne.symm ne) with far | far <;> omega
  have nodup : (P.among e f).Nodup := by
    have : P.places.Nodup := (List.pairwise_map.mp h.names).imp fun {a b} ne (e : a = b) => ne (by rw [e])
    exact this.filter _
  generalize P.among e f = l at only nodup hx
  match l with
  | [] => cases hx
  | [y] => rw [only y List.mem_cons_self]
  | y :: z :: _ =>
    have a := only y List.mem_cons_self
    have b := only z (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [a,b] at nodup
    exact absurd List.mem_cons_self (List.nodup_cons.mp nodup).1

theorem bitsBelow_lt {v b : Nat} (h : v < b) : v < 2^bitsBelow b := by
  have : v ≤ b-1 := by omega
  exact Nat.lt_of_le_of_lt this Nat.lt_log2_self

/-- An ordinary place that leaves room for others belongs to the only table of its name, and this table has a limit. -/
theorem Package.room_limit {T : String} {p : Place} (ordinary : p.part.isLane ≠ true) (plain : p.part ≠ .compact) (narrow : P.room T p < 256) : p.part = .whole ∧
    ∃ t b, P.spec.tables.filter (·.name == T) = [t] ∧ t.name = T ∧ t.limit P.spec = some b ∧ P.room T p = bitsBelow b := by
  unfold Package.room at narrow ⊢
  split at narrow
  · exact absurd ‹p.part = .compact› plain
  · next k w lane => exact absurd (by rw [lane]; rfl) ordinary
  · next whole =>
    refine ⟨whole,?_⟩
    split at narrow
    · next t one =>
      cases e : t.limit P.spec with
      | none => rw [e] at narrow; exact absurd narrow (by decide)
      | some b =>
        have mem : t ∈ P.spec.tables.filter (·.name == T) := by rw [one]; exact List.mem_cons_self
        exact ⟨t,b,one,by simpa using (List.mem_filter.mp mem).2,e,rfl⟩
    · exact absurd narrow (by decide)
  · exact absurd narrow (by decide)

/-- The only table of its name. -/
theorem only_table {ts : List Spec.Table} {T : String} {t u : Spec.Table} (one : ts.filter (·.name == T) = [t]) (mem : u ∈ ts)
    (name : u.name = T) : u = t :=
  List.mem_singleton.mp (one ▸ List.mem_filter.mpr ⟨mem,by simpa using name⟩)

theorem Package.lane_bound {s : Spec.State} (valid : Spec.Valid P.spec s) {T : String} {p : Place}
    (lane : p.part.isLane = true) (narrow : P.room T p < 256) (ks : List Nat) :
    Exec.spread s T p.part ks < 2^P.room T p := by
  cases h : p.part <;> rw [h] at lane <;> try contradiction
  rename_i k w
  simp only [Package.room,h] at narrow ⊢
  split at narrow
  · next yes =>
    rw [ite_eq_left yes]
    obtain ⟨c,mem,ok⟩ := List.any_eq_true.mp ((Bool.and_eq_true _ _).mp yes).2
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    change s T [k] < _
    rw [← ok.1.1]
    exact Nat.lt_of_lt_of_le (Storage.Lanes.caps_true valid c mem _ ok.1.2) ok.2
  · exact absurd narrow (by decide)

/-- In a state that a call can find, a value fits its place whatever words its keys are. -/
theorem Package.room_proper {s : Spec.State} (good : Spec.Proper P.spec s) {T : String} {p : Place} (narrow : P.room T p < 256)
    {ks : List Nat} (small : ∀ k ∈ ks, k < modulus) : Exec.spread s T p.part ks < 2^P.room T p := by
  by_cases lane : p.part.isLane = true
  · exact P.lane_bound good.1 lane narrow ks
  by_cases short : p.part = .compact
  · simp only [Package.room,short,Exec.spread,Piece.at,Piece.keys,Piece.of,Piece.escape]
    by_cases bound : s T ks < 2^65 - 1 <;> simp [bound] <;> omega
  obtain ⟨whole,t,b,one,name,limit,is⟩ := P.room_limit lane short narrow
  rw [is,whole]
  change s T ks < _
  by_cases z : s T ks = 0
  · rw [z]; exact Nat.two_pow_pos _
  obtain ⟨u,mem,same,suit⟩ := good.2 T ks z
  obtain rfl := only_table one mem same
  exact bitsBelow_lt (name ▸ Spec.Table.limit_holds good.1 limit (suit.fits small))

/-- If the keys are of the types of one table in this word, every value there fits, unless one has the whole word and is
alone there. -/
theorem Package.Parted.fitting (h : P.Parted) {s : Spec.State} (valid : Spec.Valid P.spec s) {c : Storage.Cell}
    {x : String × Place} (hx : x ∈ P.among c.entry c.field) {t : Spec.Table} (mem : t ∈ P.spec.tables) (name : t.name = x.1)
    (keys : Spec.Bounded (t.keys.map (·.bound)) c.keys) :
    P.Fitting (Exec.spread s) c ∨ ∃ x, P.among c.entry c.field = [x] ∧ x.2.shift = 0 := by
  by_cases wide : ∃ x ∈ P.among c.entry c.field, 256 ≤ P.room x.1 x.2
  · obtain ⟨x,hx,wide⟩ := wide
    exact .inr ⟨x,h.alone hx wide⟩
  have narrow (y) (hy : y ∈ P.among c.entry c.field) : P.room y.1 y.2 < 256 := Nat.not_le.mp fun le => wide ⟨y,hy,le⟩
  refine .inl fun y hy => ?_
  by_cases lane : y.2.part.isLane = true
  · exact P.lane_bound valid lane (narrow y hy) _
  by_cases short : y.2.part = .compact
  · simp only [Package.room,short,Exec.spread,Piece.at,Piece.keys,Piece.of,Piece.escape]
    split <;> omega
  obtain ⟨whole,u,b,one,called,limit,is⟩ := P.room_limit lane short (narrow y hy)
  have fit : Spec.Bounded (u.keys.map (·.bound)) c.keys := by
    by_cases e : x = y
    · subst e; exact only_table one mem name ▸ keys
    have m : t.keys.map (·.bound) ∈ P.ranges x.1 :=
      List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨mem,by simpa using name⟩,rfl⟩
    rw [h.ranges hx hy e,Package.ranges,one,List.map_cons,List.map_nil,List.mem_singleton] at m
    exact m ▸ keys
  rw [is,whole]
  change s y.1 c.keys < _
  exact bitsBelow_lt (called ▸ Spec.Low.valid valid _ _ _ fit b limit)

end Hence.Core
