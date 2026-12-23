import Hence.Core.Exec.Statement

/-! Two versions on one storage.

The next version finds the tables of the last one. A table that it takes over
keeps its place, and a new number gets a place of its own. Then the storage that
stands for the state after the change under the common layout also stands for it
under the layout of the next version. -/
namespace Hence.Core.Sound
open EVM (Bytes Hash modulus)
open Storage

/-- The two fields are the same words of the storage, for all keys. -/
def sameCells : Entry → Nat → Entry → Nat → Bool
  | .scalar s, i, .scalar s', i' => s[i]?.isSome && s[i]? == s'[i']?
  | .direct s b, i, .direct s' b', i' => s[i]?.isSome && s[i]? == s'[i']? && b == b'
  | .hashed t ws n, i, .hashed t' ws' n', i' => t == t' && ws == ws' && i == i' && decide (i < n) && decide (i' < n')
  | _, _, _, _ => false

def fieldsOf : Entry → Nat
  | .scalar s | .direct s _ => s.length
  | .hashed _ _ n => n

/-- Every table of `P` lies where `Q` has the table that `carry` names, and `P` uses no other place. -/
def placed (P Q : Package) (carry : List (String × String)) : Bool :=
  P.layout.tagBytes == Q.layout.tagBytes && P.layout.fieldBits == Q.layout.fieldBits &&
  (List.range P.layout.entries.length).all fun k => match P.layout.entries[k]? with
    | none => false
    | some e => (List.range (fieldsOf e)).all fun i =>
      match P.places.find? (fun p => p.2.entry = k ∧ p.2.field = i) with
      | none => false
      | some (t,_) => match carry.lookup t with
        | none => false
        | some t' => match Q.places.lookup t' with
          | none => false
          | some p => match Q.layout.entries[p.entry]? with
            | none => false
            | some e' => sameCells e i e' p.field &&
              (Q.places.find? (fun q => q.2.entry = p.entry ∧ q.2.field = p.field)).map Prod.fst == some t'

variable [H : Hash] {P Q : Package} {carry : List (String × String)} {asked : List Bytes} {phys : Nat → Nat}
  {s t : Spec.State}

/-- For a cell of `P` there is one of `Q` at the same place. -/
theorem placed_cell (ok : placed P Q carry = true) {c : Cell} (vc : P.layout.Valid c) :
    ∃ d x x', Q.layout.Valid d ∧ d.keys = c.keys ∧ Q.layout.slot d = P.layout.slot c ∧
      Q.layout.preimage d = P.layout.preimage c ∧ carry.lookup x = some x' ∧
      (∀ t : Spec.State, P.cells t c = t x c.keys) ∧ ∀ s : Spec.State, Q.cells s d = s x' c.keys := by
  obtain ⟨e,he,ad⟩ := vc
  obtain ⟨k,ks,i⟩ := c
  dsimp only at he ad
  simp only [placed,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨tag,_⟩,all⟩ := ok
  have here := all k (List.getElem?_eq_some_iff.mp he).1
  rw [he] at here
  have small : i < fieldsOf e := by
    cases e <;> exact ad.2
  have here := List.all_eq_true.mp here i (List.mem_range.mpr small)
  split at here
  · contradiction
  next x _ hp =>
  split at here
  · contradiction
  next x' hc =>
  split at here
  · contradiction
  next p hq =>
  split at here
  · contradiction
  next e' he' =>
  simp only [Bool.and_eq_true,beq_iff_eq] at here
  obtain ⟨cells,first⟩ := here
  obtain ⟨y,hy,hx⟩ := Option.map_eq_some_iff.mp first
  have readP (t : Spec.State) : P.cells t ⟨k,ks,i⟩ = t x ks := by unfold Package.cells; rw [hp]
  have readQ (s : Spec.State) : Q.cells s ⟨p.entry,ks,p.field⟩ = s x' ks := by
    unfold Package.cells
    dsimp only
    rw [hy,← hx]
  refine ⟨⟨p.entry,ks,p.field⟩,x,x',?_,rfl,?_,?_,hc,readP,readQ⟩
  · refine ⟨e',he',?_⟩
    dsimp only
    cases e <;> cases e' <;> simp only [sameCells,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Bool.false_eq_true] at cells
    · refine ⟨ad.1,?_⟩
      have := cells.1; rw [cells.2] at this
      exact (List.getElem?_eq_some_iff.mp (Option.eq_some_of_isSome this)).1
    · refine ⟨cells.2 ▸ ad.1,?_⟩
      have := cells.1.1; rw [cells.1.2] at this
      exact (List.getElem?_eq_some_iff.mp (Option.eq_some_of_isSome this)).1
    · obtain ⟨⟨⟨⟨_,rfl⟩,_⟩,_⟩,lt⟩ := cells
      exact ⟨ad.1,lt⟩
  · unfold Layout.slot
    dsimp only
    rw [he,he',tag]
    cases e <;> cases e' <;> simp only [sameCells,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Bool.false_eq_true] at cells
    · dsimp only; rw [cells.2]
    · dsimp only; rw [cells.1.2]
    · obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,_⟩,_⟩ := cells
      rfl
  · unfold Layout.preimage
    dsimp only
    rw [he,he',tag]
    cases e <;> cases e' <;> simp only [sameCells,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Bool.false_eq_true] at cells
    all_goals first
      | rfl
      | (obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,_⟩,_⟩ := cells
         rfl)

theorem placed_sound (ok : placed P Q carry = true) (rep : Represents Q.layout asked phys (Q.cells s))
    (same : ∀ x x', carry.lookup x = some x' → ∀ ks, t x ks = s x' ks) :
    Represents P.layout asked phys (P.cells t) := by
  constructor
  · intro c vc ac
    obtain ⟨d,x,x',vd,_,slot,pre,hc,readP,readQ⟩ := placed_cell ok vc
    rw [← slot,rep.read vd (fun b e => ac b (pre ▸ e)),readP,readQ,same x x' hc]
  · intro c vc ac
    obtain ⟨d,x,x',vd,_,slot,pre,hc,readP,readQ⟩ := placed_cell ok vc
    rw [readP,same x x' hc,← readQ s]
    exact rep.fresh vd fun a => ac fun b e => a b (pre.symm ▸ e)

end Hence.Core.Sound
