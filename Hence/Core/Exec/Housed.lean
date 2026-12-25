import Hence.Core.Exec.Goal
import Hence.Core.Exec.Text

/-! What `Package.housed` is for: the storage and the invariants determine every entry of every table. -/
namespace Hence.Core
open EVM (modulus)
open Storage

theorem fits_hosts {keys : List Spec.Ty} {widths : List Nat} {ks : List Nat} (len : ks.length = keys.length)
    (same : keys.length = widths.length) (small : ∀ x ∈ ks.zip keys, x.1 < x.2.bound.getD modulus)
    (wide : ∀ x ∈ keys.zip widths, x.1.bound.getD modulus ≤ 256^x.2) : Fits ks widths := by
  induction ks generalizing keys widths with
  | nil => cases keys <;> cases widths <;> simp_all [Fits]
  | cons k ks ih =>
    match keys, widths with
    | [],_ => contradiction
    | _ :: _,[] => contradiction
    | t :: ts, w :: ws =>
      simp only [List.zip_cons_cons,List.forall_mem_cons] at small wide
      exact ⟨Nat.lt_of_lt_of_le small.1 wide.1,ih (Nat.succ.inj len) (Nat.succ.inj same) small.2 wide.2⟩

theorem same_place {α β : Type} {f : α → β} {l : List α} (own : (l.map f).Nodup) {x y : α} (hx : x ∈ l) (hy : y ∈ l)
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

/-- For every table with places, each part of its values and all keys of the right types, the storage has a
cell of its own, and `Stands` says what is in it. -/
theorem Package.housed_cell {P : Package} (ok : P.housed = true) {t : Spec.Table} (placed : P.placed t = true)
    {part : Piece} (one : part ∈ t.value.pieces) :
    ∃ p, (t.name,p) ∈ P.places ∧ p.part = part ∧ ∀ ks, ks.length = t.keys.length →
      (∀ x ∈ ks.zip t.keys, x.1 < x.2.bound.getD modulus) →
      P.layout.Valid ⟨p.entry,ks,p.field⟩ ∧ ∀ s, P.cells s ⟨p.entry,ks,p.field⟩ = part.of (s t.name ks) := by
  simp only [Package.housed,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨_,own⟩,_⟩ := ok
  obtain ⟨⟨name,p⟩,member,here⟩ := List.any_eq_true.mp (List.all_eq_true.mp placed part one)
  simp only [Bool.and_eq_true,beq_iff_eq] at here
  obtain ⟨⟨rfl,rfl⟩,here⟩ := here
  rw [Option.any_eq_true] at here
  obtain ⟨e,at_,house⟩ := here
  refine ⟨p,member,rfl,fun ks len small => ⟨⟨e,at_,?_⟩,fun s => ?_⟩⟩
  · cases e with
    | scalar slots =>
      simp only [Entry.hosts,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq] at house
      rw [house.1] at len
      exact ⟨List.eq_nil_of_length_eq_zero len,house.2⟩
    | direct banks bits =>
      simp only [Entry.hosts,Bool.and_eq_true,decide_eq_true_eq] at house
      obtain ⟨one,field⟩ := house
      split at one
      · next k eq =>
        rw [eq] at len small
        obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp len
        exact ⟨⟨x,rfl,Nat.lt_of_lt_of_le (small (x,k) List.mem_cons_self) (of_decide_eq_true one)⟩,field⟩
      · cases one
    | hashed tag widths fields =>
      simp only [Entry.hosts,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at house
      exact ⟨fits_hosts len house.1.1 small house.2,house.1.2⟩
  · unfold Package.cells
    cases found : P.places.find? (fun q => q.2.entry = p.entry ∧ q.2.field = p.field) with
    | none => exact absurd (List.find?_eq_none.mp found _ member) (by simp)
    | some q =>
      have same := List.find?_some found
      simp only [decide_eq_true_eq] at same
      have : q = (t.name,p) :=
        same_place own (List.mem_of_find?_eq_some found) member (Prod.ext same.1 same.2)
      subst this
      rfl

/-- Two states with the same storage have the same entries in every table with places, strings included. -/
theorem Package.placed_same {P : Package} (ok : P.housed = true) {t : Spec.Table} (placed : P.placed t = true)
    {s u : Spec.State} (same : ∀ c, P.layout.Valid c → P.cells s c = P.cells u c) {ks : List Nat}
    (len : ks.length = t.keys.length) (small : ∀ x ∈ ks.zip t.keys, x.1 < x.2.bound.getD modulus)
    (hs : t.value.has (s t.name ks) = true) (hu : t.value.has (u t.name ks) = true) : s t.name ks = u t.name ks := by
  have each : ∀ part ∈ t.value.pieces, part.of (s t.name ks) = part.of (u t.name ks) := fun part one => by
    obtain ⟨p,_,_,cell⟩ := P.housed_cell ok placed one
    have ⟨valid,is⟩ := cell ks len small
    rw [← is s,← is u]; exact same _ valid
  generalize t.value = ty at each hs hu
  cases ty with
  | text most =>
    rw [Piece.has_text,decide_eq_true_eq] at hs hu
    have wide : most ≤ 32*((most+31)/32) := by omega
    refine (Piece.text_eq (Nat.le_trans hs wide) (Nat.le_trans hu wide)).mpr ⟨each .length List.mem_cons_self,fun i lt => ?_⟩
    exact each (.word i) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_range.mpr lt,rfl⟩))
  | _ => exact each .whole List.mem_cons_self

/-- Two valid states with the same storage have the same tables. So no table and no part of a string is missing in
what `Stands` and `Valid` say. -/
theorem Package.housed_same {P : Package} (ok : P.housed = true) {t : Spec.Table} (mem : t ∈ P.spec.tables)
    {s u : Spec.State} (same : ∀ c, P.layout.Valid c → P.cells s c = P.cells u c) (hs : Spec.Valid P.spec s)
    (hu : Spec.Valid P.spec u) {ks : List Nat} (len : ks.length = t.keys.length)
    (small : ∀ x ∈ ks.zip t.keys, x.1 < x.2.bound.getD modulus) : s t.name ks = u t.name ks := by
  have all := ok
  simp only [Package.housed,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true] at all
  rcases all.2.2 t mem with placed | computed
  · exact P.placed_same ok placed same len small (hs.1 t mem ks) (hu.1 t mem ks)
  simp only [Package.computed,Bool.and_eq_true,List.isEmpty_iff] at computed
  obtain ⟨none_,computed⟩ := computed
  obtain ⟨i,rule,fixes⟩ := List.any_eq_true.mp computed
  rw [none_] at len
  rw [List.eq_nil_of_length_eq_zero len]
  refine Spec.fixes_same (fun T h => ?_) fixes (hs.2 i rule) (hu.2 i rule)
  simp only [Bool.and_eq_true] at h
  obtain ⟨v,there,h⟩ := List.any_eq_true.mp h.2
  simp only [Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at h
  obtain ⟨⟨rfl,flat⟩,placed⟩ := h
  exact P.placed_same ok placed same (by rw [flat]; rfl) (by simp) (hs.1 v there []) (hu.1 v there [])

end Hence.Core
