import Hence.EVM.Storage

/-! Slots as Solidity and Vyper compute them: a way that begins at a literal slot. An index moves within an array, a
constant moves to a field of a record, and a hash of the slot reached so far leads to the values of a mapping or to the
elements of a dynamic array.

This file is about the numbers on such a way and has no hash. Two ways either differ somewhere for all keys, or the keys
can be told from the numbers. -/
namespace Hence.Core.Storage
open EVM (Bytes write)

/-- An array: an index below `count` moves by `stride` slots. What follows begins `start` slots further on. -/
structure Dim where
  count : Nat
  stride : Nat
  start : Nat := 0
  deriving DecidableEq, Repr

/-- `start` slots from here, and then one index after the other. -/
structure Row where
  start : Nat := 0
  dims : List Dim := []
  deriving DecidableEq, Repr

/-- One hash and the way behind it. A mapping hashes a key of so many bytes with the slot, a dynamic array the slot alone. -/
abbrev Link := Option Nat × Row

def along : List Dim → List Nat → Nat
  | d::ds, k::ks => k*d.stride + d.start + along ds ks
  | _, _ => 0

/-- How far these indices lead. Keys that the row does not need are ignored. -/
def Row.far (r : Row) (ks : List Nat) : Nat := r.start + along r.dims ks

/-- What is hashed with the slot at each link, and how far the way goes on behind the hash. -/
def links : List Link → List Nat → List (Bytes × Nat)
  | [], _ => []
  | (some w,r)::ls, ks => (write w (ks.headD 0),r.far (ks.drop 1)) :: links ls ((ks.drop 1).drop r.dims.length)
  | (none,r)::ls, ks => ([],r.far ks) :: links ls (ks.drop r.dims.length)

/-- The bounds of the keys, in order. -/
def limits : List Link → List Nat
  | [] => []
  | (some w,r)::ls => 256^w :: (r.dims.map (·.count) ++ limits ls)
  | (none,r)::ls => r.dims.map (·.count) ++ limits ls

/-- As many keys as bounds, and each below its own. -/
def Below : List Nat → List Nat → Prop
  | [], [] => True
  | k::ks, n::ns => k < n ∧ Below ks ns
  | _, _ => False

/-! ### What is checked -/

/-- So many slots lie between the first and the last place of these arrays, both included. -/
def span : List Dim → Nat
  | [] => 1
  | d::ds => (d.count-1)*d.stride + d.start + span ds

/-- Every element ends before the next one begins. -/
def fine : List Dim → Bool
  | [] => true
  | d::ds => d.start + span ds ≤ d.stride && fine ds

/-- Two rows from the same point never meet: one ends before the other begins, or both have elements of one size and the
    places in an element never meet. -/
def dimsApart (a : Nat) (ds : List Dim) (b : Nat) (es : List Dim) : Bool :=
  a + span ds ≤ b || b + span es ≤ a || match ds, es with
    | d::ds, e::es => d.stride == e.stride && a + d.start + span ds ≤ d.stride && b + e.start + span es ≤ d.stride &&
        dimsApart (a+d.start) ds (b+e.start) es
    | _, _ => false

def Row.apart (r s : Row) : Bool := dimsApart r.start r.dims s.start s.dims

/-- Two ways that differ at some link, or in the number of links. -/
def linksApart : List Link → List Link → Bool
  | [], [] => false
  | (w,r)::ls, (u,s)::ms => w.getD 0 != u.getD 0 || r.apart s || linksApart ls ms
  | _, _ => true

/-! ### What the checks mean -/

theorem Below.drop {ks ms : List Nat} {ds : List Dim} (h : Below ks (ds.map (·.count) ++ ms)) : Below (ks.drop ds.length) ms := by
  induction ds generalizing ks with
  | nil => exact h
  | cons d ds ih =>
    cases ks with
    | nil => cases h
    | cons k ks => exact ih h.2

theorem Below.append {ks js ns ms : List Nat} (h : Below ks ns) (g : Below js ms) : Below (ks ++ js) (ns ++ ms) := by
  induction ks generalizing ns with
  | nil => cases ns <;> first | exact g | cases h
  | cons k ks ih =>
    cases ns with
    | nil => cases h
    | cons n ns => exact ⟨h.1,ih h.2⟩

theorem Below.length {ks ns : List Nat} (h : Below ks ns) : ks.length = ns.length := by
  induction ks generalizing ns with
  | nil => cases ns <;> first | rfl | cases h
  | cons k ks ih =>
    cases ns with
    | nil => cases h
    | cons n ns => exact congrArg (· + 1) (ih h.2)

/-- Keys behind those of the row change nothing. -/
theorem along_append {ks ms : List Nat} {ds : List Dim} (h : Below ks (ds.map (·.count) ++ ms)) (js : List Nat) :
    along ds (ks ++ js) = along ds ks := by
  induction ds generalizing ks with
  | nil => rfl
  | cons d ds ih =>
    cases ks with
    | nil => cases h
    | cons k ks => exact congrArg (k*d.stride + d.start + ·) (ih h.2)

theorem limits_append (ls ms : List Link) : limits (ls ++ ms) = limits ls ++ limits ms := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    obtain ⟨w,r⟩ := l
    cases w <;> simp only [List.cons_append,limits,ih,List.append_assoc]

theorem links_append {ls : List Link} (ms : List Link) {ks : List Nat} (h : Below ks (limits ls)) (js : List Nat) :
    links (ls ++ ms) (ks ++ js) = links ls ks ++ links ms js := by
  induction ls generalizing ks with
  | nil => cases ks <;> first | rfl | cases h
  | cons l ls ih =>
    obtain ⟨w,r⟩ := l
    have next {is : List Nat} (h : Below is (r.dims.map (·.count) ++ limits ls)) :
        r.far (is ++ js) = r.far is ∧ (is ++ js).drop r.dims.length = is.drop r.dims.length ++ js := by
      refine ⟨congrArg (r.start + ·) (along_append h js),List.drop_append_of_le_length ?_⟩
      rw [h.length,List.length_append,List.length_map]; exact Nat.le_add_right _ _
    cases w with
    | none =>
      have ⟨a,b⟩ := next h
      simp only [List.cons_append,links,a,b,ih h.drop]
    | some w =>
      cases ks with
      | nil => cases h
      | cons k ks =>
        have ⟨a,b⟩ := next h.2
        simp only [List.cons_append,links,List.headD_cons,List.drop_succ_cons,List.drop_zero,a,b,ih h.2.drop]

theorem along_lt {ks ms : List Nat} {ds : List Dim} (h : Below ks (ds.map (·.count) ++ ms)) : along ds ks < span ds := by
  induction ds generalizing ks with
  | nil => exact Nat.one_pos
  | cons d ds ih =>
    cases ks with
    | nil => cases h
    | cons k ks =>
      have rest := ih h.2
      have first : k*d.stride ≤ (d.count-1)*d.stride := Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt h.1)
      simp only [along,span]
      omega

/-- Quotient and remainder. -/
private theorem parts_eq {k j s a b : Nat} (ha : a < s) (hb : b < s) (e : k*s + a = j*s + b) : k = j ∧ a = b := by
  have same : k = j := by
    rcases Nat.lt_trichotomy k j with lt | same | lt
    · have := Nat.mul_le_mul_right s (Nat.succ_le_of_lt lt)
      rw [Nat.succ_mul] at this; omega
    · exact same
    · have := Nat.mul_le_mul_right s (Nat.succ_le_of_lt lt)
      rw [Nat.succ_mul] at this; omega
  subst same
  exact ⟨rfl,Nat.add_left_cancel e⟩

theorem along_inj {ds : List Dim} (ok : fine ds = true) {ks js ms ns : List Nat} (hk : Below ks (ds.map (·.count) ++ ms))
    (hj : Below js (ds.map (·.count) ++ ns)) (e : along ds ks = along ds js) : ks.take ds.length = js.take ds.length := by
  induction ds generalizing ks js with
  | nil => rfl
  | cons d ds ih =>
    simp only [fine,Bool.and_eq_true,decide_eq_true_eq] at ok
    cases ks with
    | nil => cases hk
    | cons k ks =>
    cases js with
    | nil => cases hj
    | cons j js =>
      have a := along_lt hk.2
      have b := along_lt hj.2
      simp only [along,Nat.add_assoc] at e
      have ⟨same,rest⟩ := parts_eq (by omega) (by omega) e
      rw [List.length_cons,List.take_succ_cons,List.take_succ_cons,same,ih ok.2 hk.2 hj.2 (Nat.add_left_cancel rest)]

theorem dimsApart_ne : ∀ {a b : Nat} {ds es : List Dim}, dimsApart a ds b es = true → ∀ {ks js ms ns : List Nat},
    Below ks (ds.map (·.count) ++ ms) → Below js (es.map (·.count) ++ ns) → a + along ds ks ≠ b + along es js := by
  intro a b ds
  induction ds generalizing a b with
  | nil =>
    intro es ok ks js ms ns hk hj e
    have x := along_lt hk
    have y := along_lt hj
    unfold dimsApart at ok
    simp only [Bool.or_false,Bool.or_eq_true,decide_eq_true_eq] at ok
    omega
  | cons d ds ih =>
    intro es ok ks js ms ns hk hj e
    have x := along_lt hk
    have y := along_lt hj
    unfold dimsApart at ok
    rcases (Bool.or_eq_true _ _).mp ok with ok | ok
    · simp only [Bool.or_eq_true,decide_eq_true_eq] at ok
      omega
    cases es with
    | nil => cases ok
    | cons f es =>
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨same,left⟩,right⟩,inner⟩ := ok
      cases ks with
      | nil => cases hk
      | cons k ks =>
      cases js with
      | nil => cases hj
      | cons j js =>
        have x := along_lt hk.2
        have y := along_lt hj.2
        simp only [along,← same] at e
        have e : k*d.stride + (a + d.start + along ds ks) = j*d.stride + (b + f.start + along es js) := by omega
        exact ih inner hk.2 hj.2 (parts_eq (by omega) (by omega) e).2

theorem linksApart_ne : ∀ {ls ms : List Link}, linksApart ls ms = true → ∀ {ks js : List Nat}, Below ks (limits ls) →
    Below js (limits ms) → links ls ks ≠ links ms js
  | [], [], ok => by cases ok
  | [], (none,_)::_, _ | [], (some _,_)::_, _ => fun _ _ e => by cases e
  | (none,_)::_, [], _ | (some _,_)::_, [], _ => fun _ _ e => by cases e
  | (w,r)::ls, (u,s)::ms, ok => by
    intro hk hj e
    simp only [linksApart,Bool.or_eq_true,bne_iff_ne,ne_eq] at ok
    -- the pieces of both sides, whatever the kind of the links is
    have cut {w : Option Nat} {r : Row} {ls : List Link} {ks : List Nat} (h : Below ks (limits ((w,r)::ls))) :
        ∃ key is, links ((w,r)::ls) ks = (key,r.far is) :: links ls (is.drop r.dims.length) ∧ key.length = w.getD 0 ∧
          Below is (r.dims.map (·.count) ++ limits ls) := by
      cases w with
      | none => exact ⟨_,_,rfl,rfl,h⟩
      | some w =>
        cases ks with
        | nil => cases h
        | cons k ks => exact ⟨_,ks,rfl,EVM.write_length ..,h.2⟩
    obtain ⟨key,is,here,len,low⟩ := cut hk
    obtain ⟨key',is',here',len',low'⟩ := cut hj
    rw [here,here'] at e
    simp only [List.cons.injEq,Prod.mk.injEq] at e
    obtain ⟨⟨keys,offs⟩,rest⟩ := e
    rcases ok with (ne | far) | later
    · exact ne (len.symm.trans ((congrArg List.length keys).trans len'))
    · exact dimsApart_ne far low low' offs
    · exact linksApart_ne later low.drop low'.drop rest

private theorem drop_take_eq {α : Type} {n : Nat} {a b : List α} (front : a.take n = b.take n) (back : a.drop n = b.drop n) : a = b := by
  rw [← List.take_append_drop n a,← List.take_append_drop n b,front,back]

theorem write_inj {n a b : Nat} (ha : a < 256^n) (hb : b < 256^n) (h : write n a = write n b) : a = b := by
  have := congrArg (EVM.read n) h
  rwa [EVM.read_write,EVM.read_write,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at this

/-- The keys can be told from the numbers. -/
theorem links_inj : ∀ {ls : List Link}, (∀ l ∈ ls, fine l.2.dims = true) → ∀ {ks js : List Nat}, Below ks (limits ls) →
    Below js (limits ls) → links ls ks = links ls js → ks = js
  | [], _, ks, js, hk, hj, _ => by cases ks <;> cases js <;> first | rfl | exact (hk : False).elim | exact (hj : False).elim
  | (w,r)::ls, ok, ks, js, hk, hj, e => by
    have here := ok _ List.mem_cons_self
    have next {is is' : List Nat} (h : Below is (r.dims.map (·.count) ++ limits ls)) (h' : Below is' (r.dims.map (·.count) ++ limits ls))
        (far : r.far is = r.far is') (rest : links ls (is.drop r.dims.length) = links ls (is'.drop r.dims.length)) : is = is' :=
      drop_take_eq (along_inj here h h' (Nat.add_left_cancel far))
        (links_inj (fun l m => ok l (List.mem_cons_of_mem _ m)) h.drop h'.drop rest)
    cases w with
    | none =>
      simp only [links,List.cons.injEq,Prod.mk.injEq] at e
      exact next hk hj e.1.2 e.2
    | some w =>
      cases ks with
      | nil => cases hk
      | cons k ks =>
      cases js with
      | nil => cases hj
      | cons j js =>
        simp only [links,List.cons.injEq,Prod.mk.injEq] at e
        rw [write_inj hk.1 hj.1 e.1.1,next hk.2 hj.2 e.1.2 e.2]

theorem Row.far_lt {r : Row} {ks ms : List Nat} (h : Below ks (r.dims.map (·.count) ++ ms)) : r.far ks < r.start + span r.dims :=
  Nat.add_lt_add_left (along_lt h) _

/-- So many slots behind a hash belong to one record. -/
def reach (ls : List Link) : Nat := ls.foldr (fun l n => max (l.2.start + span l.2.dims) n) 0

theorem links_reach : ∀ {ls : List Link} {ks : List Nat}, Below ks (limits ls) → ∀ x ∈ links ls ks, x.2 < reach ls
  | [], _, _, _, m => by cases m
  | (none,r)::ls, ks, h, x, m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact Nat.lt_of_lt_of_le (Row.far_lt h) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (links_reach h.drop x m) (Nat.le_max_right _ _)
  | (some w,r)::ls, [], h, _, _ => by cases h
  | (some w,r)::ls, k::ks, h, x, m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact Nat.lt_of_lt_of_le (Row.far_lt h.2) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (links_reach h.2.drop x m) (Nat.le_max_right _ _)

end Hence.Core.Storage
