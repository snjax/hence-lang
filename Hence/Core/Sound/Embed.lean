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

def _root_.Hence.Core.Storage.Entry.isScalar : Entry → Bool
  | .scalar _ => true
  | _ => false

/-- Every table of `P` lies where `Q` has the table that `carry` names. The tables in `single` have no keys. Those in
    `free` need no counterpart, `Q` does not say what is there. They hold no strings. -/
def placed (P Q : Package) (carry : List (String × String)) (single free : List String) : Bool :=
  P.layout.tagBytes == Q.layout.tagBytes && P.layout.fieldBits == Q.layout.fieldBits &&
  (List.range P.layout.entries.length).all fun k => match P.layout.entries[k]? with
    | none => false
    | some e => (List.range (fieldsOf e)).all fun i =>
      match P.places.find? (fun p => p.2.entry = k ∧ p.2.field = i) with
      | none => false
      | some (t,h) => if free.contains t then e.isScalar && h.part == .whole && P.places.lookup t == some ⟨k,i,.whole⟩ else
        (!single.contains t || e.isScalar) && match carry.lookup t with
        | none => false
        | some t' => match Q.places.find? (fun q => q.1 = t' ∧ q.2.part = h.part) with
          | none => false
          | some (_,p) => match Q.layout.entries[p.entry]? with
            | none => false
            | some e' => sameCells e i e' p.field &&
              (Q.places.find? (fun q => q.2.entry = p.entry ∧ q.2.field = p.field)).map (fun q => (q.1,q.2.part)) == some (t',h.part)

variable [H : Hash] {P Q : Package} {carry : List (String × String)} {single free : List String} {asked : List Bytes}
  {phys left l : Nat → Nat} {s t : Spec.State}

omit H in
theorem placed_bits (ok : placed P Q carry single free = true) : P.layout.fieldBits = Q.layout.fieldBits := by
  simp only [placed,Bool.and_eq_true,beq_iff_eq] at ok
  exact ok.1.2

/-- For a cell of `P` there is one of `Q` at the same place, or its table is free. -/
theorem placed_cell (ok : placed P Q carry single free = true) {c : Cell} (vc : P.layout.Valid c) :
    (∃ x, x ∈ free ∧ c.keys = [] ∧ P.places.lookup x = some ⟨c.entry,c.field,.whole⟩ ∧ P.layout.preimage c = none ∧
      ∀ t : Spec.State, P.cells t c = t x c.keys) ∨
    ∃ d x x' part, x ∉ free ∧ (x ∈ single → c.keys = []) ∧ Q.layout.Valid d ∧ d.keys = c.keys ∧
      Q.layout.slot d = P.layout.slot c ∧
      Q.layout.preimage d = P.layout.preimage c ∧ carry.lookup x = some x' ∧
      (∀ t : Spec.State, P.cells t c = Piece.of part (t x c.keys)) ∧
      ∀ s : Spec.State, Q.cells s d = part.of (s x' c.keys) := by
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
  next x h hp =>
  have readP (t : Spec.State) : P.cells t ⟨k,ks,i⟩ = h.part.of (t x ks) := by unfold Package.cells; rw [hp]
  have alone (h : e.isScalar = true) : ks = [] ∧ P.layout.preimage ⟨k,ks,i⟩ = none := by
    cases e <;> first | contradiction | exact ⟨ad.1,by unfold Layout.preimage; dsimp only; rw [he]⟩
  split at here
  · next f =>
    simp only [Bool.and_eq_true,beq_iff_eq] at here
    exact .inl ⟨x,List.contains_iff_mem.mp f,(alone here.1.1).1,here.2,(alone here.1.1).2,fun t => by rw [readP,here.1.2]; rfl⟩
  next nf =>
  right
  rw [Bool.and_eq_true] at here
  obtain ⟨shape,here⟩ := here
  split at here
  · contradiction
  next x' hc =>
  split at here
  · contradiction
  next p _ =>
  split at here
  · contradiction
  next e' he' =>
  simp only [Bool.and_eq_true,beq_iff_eq] at here
  obtain ⟨cells,first⟩ := here
  obtain ⟨y,hy,hx⟩ := Option.map_eq_some_iff.mp first
  simp only [Prod.mk.injEq] at hx
  have readQ (s : Spec.State) : Q.cells s ⟨p.entry,ks,p.field⟩ = h.part.of (s x' ks) := by
    unfold Package.cells
    dsimp only
    rw [hy,← hx.1,← hx.2]
  refine ⟨⟨p.entry,ks,p.field⟩,x,x',h.part,fun m => nf (List.contains_iff_mem.mpr m),fun m => ?_,?_,rfl,?_,?_,hc,readP,readQ⟩
  · rw [List.contains_iff_mem.mpr m] at shape
    exact (alone shape).1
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

/-- Where a table without keys lies. -/
def _root_.Hence.Core.Package.slotOf (P : Package) (x : String) : Nat :=
  match P.places.lookup x with
  | some p => P.layout.slot ⟨p.entry,[],p.field⟩
  | none => 0

theorem placed_sound (ok : placed P Q carry single free = true) (rep : Represents Q.layout asked phys (Q.cells s) left)
    (same : ∀ x x' ks, x ∉ free → carry.lookup x = some x' → (x ∈ single → ks = []) → t x ks = s x' ks)
    (own : ∀ x ∈ free, t x [] = phys (P.slotOf x)) (rest : ∀ x, P.layout.Outside asked x → phys x = l x) :
    Represents P.layout asked phys (P.cells t) l := by
  refine ⟨?_,?_,rest⟩
  · intro c vc ac
    rcases placed_cell ok vc with ⟨x,f,keys,at_,_,readP⟩ | ⟨d,x,x',_,nf,sg,vd,_,slot,pre,hc,readP,readQ⟩
    · rw [readP,keys,own x f]
      unfold Package.slotOf
      rw [at_,← keys]
    · rw [← slot,rep.read vd (fun b e => ac b (pre ▸ e)),readP,readQ,same x x' _ nf hc sg]
  · intro c vc ac
    rcases placed_cell ok vc with ⟨x,f,keys,at_,pre,readP⟩ | ⟨d,x,x',_,nf,sg,vd,_,slot,pre,hc,readP,readQ⟩
    · exact absurd (fun b e => by rw [pre] at e; cases e) ac
    · rw [readP,same x x' _ nf hc sg,← readQ s]
      exact rep.fresh vd fun a => ac fun b e => a b (pre.symm ▸ e)

end Hence.Core.Sound
