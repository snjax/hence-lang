import Hence.Core.Exec.Parts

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
  | .chain r ls, i, .chain r' ls', i' => r == r' && ls == ls' && i == 0 && i' == 0
  | _, _, _, _ => false

def fieldsOf : Entry → Nat
  | .scalar s | .direct s _ => s.length
  | .hashed _ _ n => n
  | .chain .. => 1

def _root_.Hence.Core.Storage.Entry.isScalar : Entry → Bool
  | .scalar _ => true
  | _ => false

/-- Every table of `P` lies where `Q` has the table that `carry` names, together with the same others if they share a
    word. The tables in `single` have no keys. Those in `free` need no counterpart, `Q` does not say what is there. Each of
    them is a number with a word of its own. -/
def placed (P Q : Package) (carry : List (String × String)) (single free : List String) : Bool :=
  P.layout.tagBytes == Q.layout.tagBytes && P.layout.slotFirst == Q.layout.slotFirst && P.layout.risk == Q.layout.risk &&
  (List.range P.layout.entries.length).all fun k => match P.layout.entries[k]? with
    | none => false
    | some e => (List.range (fieldsOf e)).all fun i =>
      match P.among k i with
      | [] => false
      | (t,h) :: more =>
        if free.contains t then
          e.isScalar && more.isEmpty && h == ⟨k,i,.whole,0⟩ && P.places.lookup t == some h
        else ((t,h) :: more).all (fun x => !free.contains x.1 && (!single.contains x.1 || (e.isScalar && x.2.part.keys [] == []))) &&
        match carry.lookup t with
        | none => false
        | some t' => match Q.places.find? (fun q => q.1 = t' ∧ q.2.part = h.part) with
          | none => false
          | some (_,p) => match Q.layout.entries[p.entry]? with
            | none => false
            | some e' => sameCells e i e' p.field &&
              ((t,h) :: more).map (fun x => (carry.lookup x.1,x.2.part,x.2.shift)) ==
                (Q.among p.entry p.field).map fun q => (some q.1,q.2.part,q.2.shift)

variable [H : Hash] {P Q : Package} {carry : List (String × String)} {single free : List String} {asked : List Bytes}
  {phys left l : Nat → Nat} {s t : Spec.State}

omit H in
theorem placed_risk (ok : placed P Q carry single free = true) : P.layout.risk = Q.layout.risk := by
  simp only [placed,Bool.and_eq_true,beq_iff_eq] at ok
  exact ok.1.2

omit H in
/-- Two words are equal if the same parts of equal values stand at the same bits. -/
theorem words_same {ks : List Nat} {xs ys : List (String × Place)}
    (e : xs.map (fun x => (carry.lookup x.1,x.2.part,x.2.shift)) = ys.map fun q => (some q.1,q.2.part,q.2.shift))
    (same : ∀ x ∈ xs, ∀ x', carry.lookup x.1 = some x' → t x.1 (x.2.part.keys ks) = s x' (x.2.part.keys ks)) :
    xs.foldr (fun (x,p) w => p.part.at ks (t x (p.part.keys ks)) <<< p.shift ||| w) 0 =
      ys.foldr (fun (x,p) w => p.part.at ks (s x (p.part.keys ks)) <<< p.shift ||| w) 0 := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rw [List.foldr_nil,List.foldr_nil]
    | cons => cases e
  | cons x xs ih =>
    cases ys with
    | nil => cases e
    | cons y ys =>
      obtain ⟨xn,xp⟩ := x
      obtain ⟨yn,yp⟩ := y
      simp only [List.map_cons,List.cons.injEq,Prod.mk.injEq] at e
      obtain ⟨⟨name,part_,shift⟩,rest⟩ := e
      have here := same (xn,xp) List.mem_cons_self yn name
      dsimp only at here part_ shift
      rw [List.foldr_cons,List.foldr_cons,ih rest fun x m => same x (List.mem_cons_of_mem _ m)]
      dsimp only
      rw [here,part_,shift]

/-- For a cell of `P` there is one of `Q` at the same place, or its table is free. -/
theorem placed_cell (ok : placed P Q carry single free = true) {c : Cell} (vc : P.layout.Valid c) :
    (∃ x, x ∈ free ∧ c.keys = [] ∧ P.places.lookup x = some ⟨c.entry,c.field,.whole,0⟩ ∧ P.layout.preimages c = [] ∧
      ∀ t : Spec.State, P.cells t c = t x c.keys) ∨
    ∃ d, Q.layout.Valid d ∧ Q.layout.slot d = P.layout.slot c ∧ Q.layout.preimages d = P.layout.preimages c ∧
      ∀ s t : Spec.State, (∀ x x' ks, x ∉ free → carry.lookup x = some x' → (x ∈ single → ks = []) → t x ks = s x' ks) →
        P.cells t c = Q.cells s d := by
  obtain ⟨e,he,ad⟩ := vc
  obtain ⟨k,ks,i⟩ := c
  dsimp only at he ad
  simp only [placed,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨⟨tag,order⟩,_⟩,all⟩ := ok
  have here := all k (List.getElem?_eq_some_iff.mp he).1
  rw [he] at here
  have small : i < fieldsOf e := by
    cases e <;> first | exact ad.2 | exact Nat.lt_of_le_of_lt (Nat.le_of_eq ad.2) Nat.one_pos
  have here := List.all_eq_true.mp here i (List.mem_range.mpr small)
  have alone (h : e.isScalar = true) : ks = [] ∧ P.layout.preimages ⟨k,ks,i⟩ = [] := by
    cases e <;> first | contradiction | exact ⟨ad.1,by unfold Layout.preimages; dsimp only; rw [he]⟩
  split at here
  · contradiction
  next x h more hp =>
  split at here
  · next f =>
    simp only [Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at here
    obtain ⟨⟨⟨scalar,none_⟩,rfl⟩,first⟩ := here
    subst none_
    refine .inl ⟨x,List.contains_iff_mem.mp f,(alone scalar).1,first,(alone scalar).2,fun t => ?_⟩
    rw [← hold_spread,P.hold_alone (c := ⟨k,ks,i⟩) hp rfl]; rfl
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
  obtain ⟨cells,words⟩ := here
  refine ⟨⟨p.entry,ks,p.field⟩,?_,?_,?_,fun s t same => ?_⟩
  rotate_left 3
  · unfold Package.cells
    dsimp only
    rw [hp]
    refine words_same words fun y my y' look => ?_
    have := List.all_eq_true.mp shape y my
    simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.contains_iff_mem] at this
    exact same y.1 y' _ this.1 look fun m => by
      have single := this.2.resolve_left fun no => no m
      rw [(alone single.1).1]; exact eq_of_beq single.2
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
    · obtain ⟨⟨⟨rfl,rfl⟩,_⟩,z⟩ := cells
      exact ⟨ad.1,z⟩
  · unfold Layout.slot
    dsimp only
    rw [he,he',tag,order]
    cases e <;> cases e' <;> simp only [sameCells,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Bool.false_eq_true] at cells
    · dsimp only; rw [cells.2]
    · dsimp only; rw [cells.1.2]
    · obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,_⟩,_⟩ := cells
      rfl
    · obtain ⟨⟨⟨rfl,rfl⟩,_⟩,_⟩ := cells
      rfl
  · unfold Layout.preimages
    dsimp only
    rw [he,he',tag,order]
    cases e <;> cases e' <;> simp only [sameCells,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Bool.false_eq_true] at cells
    all_goals first
      | rfl
      | (obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,_⟩,_⟩ := cells
         rfl)
      | (obtain ⟨⟨⟨rfl,rfl⟩,_⟩,_⟩ := cells
         rfl)

/-- Where a table without keys lies. -/
def _root_.Hence.Core.Package.slotOf (P : Package) (x : String) : Nat :=
  match P.places.lookup x with
  | some p => P.layout.slot ⟨p.entry,[],p.field⟩
  | none => 0

theorem placed_named (ok : placed P Q carry single free = true) : P.layout.named = Q.layout.named := by
  simp only [placed,Bool.and_eq_true,beq_iff_eq] at ok
  exact congrArg Storage.Risk.named ok.1.2

theorem placed_sound (ok : placed P Q carry single free = true) (rep : Represents Q.layout asked phys (Q.cells s) left)
    (same : ∀ x x' ks, x ∉ free → carry.lookup x = some x' → (x ∈ single → ks = []) → t x ks = s x' ks)
    (own : ∀ x ∈ free, t x [] = phys (P.slotOf x)) (rest : ∀ x, P.layout.Outside asked x → phys x = l x) :
    Represents P.layout asked phys (P.cells t) l := by
  refine ⟨?_,?_,rest⟩
  · intro c vc ac
    rcases placed_cell ok vc with ⟨x,f,keys,at_,_,readP⟩ | ⟨d,vd,slot,pre,word⟩
    · rw [readP,keys,own x f]
      unfold Package.slotOf
      rw [at_,← keys]
    · rw [← slot,rep.read vd (fun b e => placed_named ok ▸ ac b (pre ▸ e)),word s t same]
  · intro c vc ac
    rcases placed_cell ok vc with ⟨x,f,keys,at_,pre,readP⟩ | ⟨d,vd,slot,pre,word⟩
    · exact absurd (fun b e => by rw [pre] at e; cases e) ac
    · rw [word s t same]
      exact rep.fresh vd fun a => ac fun b e => (placed_named ok).symm ▸ a b (pre.symm ▸ e)

end Hence.Core.Sound
