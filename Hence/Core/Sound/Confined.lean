import Hence.Core.Sound.Calls
import Hence.Core.Exec.Parts

/-! The storage changes only where the specification changes its state.

`Package.At` says of every slot what is in it: the slot of an entry holds the entry, and every other slot holds what was
there before the contract, so in a new account nothing. A write that the specification does not know would break this at
the end of the call. Here this is said once more about two moments, in the words of the specification. -/
namespace Hence.Core
open EVM (Bytes Hash)
open World.Calls Storage

/-- The entry `T[ks]`, or a part of it, lies in the slot `x`. `T` is a table of the specification, and the keys have its types.
    The cell has the keys of the entry, and the words of a long string one more, see `Piece.keys`. -/
def Package.Lies (P : Package) [Hash] (asked : List Bytes) (T : String) (ks : List Nat) (x : Nat) : Prop :=
  (∃ t ∈ P.spec.tables, t.name = T ∧ Spec.keysFit t.keys ks) ∧
  ∃ p, (T,p) ∈ P.places ∧ ∃ cs, p.part.keys cs = ks ∧ P.layout.Valid ⟨p.entry,cs,p.field⟩ ∧
    P.layout.Asked asked ⟨p.entry,cs,p.field⟩ ∧ P.layout.slot ⟨p.entry,cs,p.field⟩ = x

/-- Nothing is in the storage but the state of the specification. -/
structure Package.Confined (P : Package) : Prop where
  /-- The storage changes only where the specification changes its state. Between two moments of a history, let the state
      be `s` at the first one and `t` at the second one. If a slot has another value now, an entry lies there that is
      different in `s` and `t`. -/
  changes : ∀ [Hash] {asked : List Bytes} {left : Nat → Nat} {x y : Sound.Account} {φ ψ : Phase} {s t : Spec.State},
    P.At asked x φ left → P.At asked y ψ left → φ.state? = some s → ψ.state? = some t →
    ∀ k, y.storage k ≠ x.storage k → ∃ T ks, P.Lies asked T ks k ∧ s T ks ≠ t T ks
  /-- A slot is zero, or an entry with a value lies there, or no entry has this slot and it holds what was there before the
      contract. In a new account that was zero, and after an upgrade it is what the first version left. -/
  values : ∀ [Hash] {asked : List Bytes} {left : Nat → Nat} {x : Sound.Account} {φ : Phase} {s : Spec.State},
    P.At asked x φ left → φ.state? = some s →
    ∀ k, (∃ T ks, P.Lies asked T ks k ∧ s T ks ≠ 0) ∨ x.storage k = 0 ∨ P.layout.Outside asked k ∧ x.storage k = left k

variable {P : Package} [H : Hash] {asked : List Bytes} {left : Nat → Nat} {x : Sound.Account} {φ : Phase} {s : Spec.State}

/-- Whenever others can see a state, the storage is exactly this state. -/
theorem Package.At.exact (h : P.At asked x φ left) (is : φ.state? = some s) :
    Represents P.layout asked x.storage (P.cells s) left := by
  match φ, h.phase with
  | .idle _, h => cases is; exact h.2.1
  | .busy none, _ => cases is
  | .busy (some _), h => cases is; exact h.2.2.1

private theorem fits_words : ∀ {ks ws : List Nat}, (∀ w ∈ ws, w ≤ 32) → Fits ks ws → ∀ k ∈ ks, k < 2^256
  | [], _, _, _, _, m => absurd m List.not_mem_nil
  | _ :: _, [], _, h, _, _ => h.elim
  | k :: ks, w :: ws, small, h, x, m => by
    rcases List.mem_cons.mp m with rfl | m
    · refine Nat.lt_of_lt_of_le h.1 (Nat.le_trans (Nat.pow_le_pow_right (by decide) (small w List.mem_cons_self)) ?_)
      decide
    · exact fits_words (fun w m => small w (List.mem_cons_of_mem _ m)) h.2 x m

private theorem below_words : ∀ {ks ns : List Nat}, (∀ n ∈ ns, n ≤ EVM.modulus) → Below ks ns → ∀ k ∈ ks, k < 2^256
  | [], _, _, _, _, m => absurd m List.not_mem_nil
  | _ :: _, [], _, h, _, _ => h.elim
  | k :: ks, n :: ns, small, h, x, m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact Nat.lt_of_lt_of_le h.1 (Nat.le_trans (small n List.mem_cons_self) (by decide))
    · exact below_words (fun n m => small n (List.mem_cons_of_mem _ m)) h.2 x m

omit H in
/-- The keys of an entry that has a slot are words. -/
theorem Package.owns_words {T : String} {p : Place} {ks : List Nat} (owns : P.owns T p = true)
    (valid : P.layout.Valid ⟨p.entry,ks,p.field⟩) : ∀ k ∈ ks, k < 2^256 := by
  obtain ⟨t,_,one⟩ := List.any_eq_true.mp owns
  simp only [Bool.and_eq_true] at one
  obtain ⟨e,at_,admits⟩ := valid
  rw [show P.layout.entries[p.entry]? = some e from at_,Option.any_some] at one
  have one := one.2
  intro k mem
  cases e with
  | scalar slots =>
    obtain ⟨rfl,_⟩ := admits
    exact absurd mem List.not_mem_nil
  | direct banks bits =>
    obtain ⟨⟨x,rfl,lt⟩,_⟩ := admits
    simp only [Entry.takes,Bool.and_eq_true,decide_eq_true_eq] at one
    rw [List.mem_singleton.mp mem]
    exact Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) one.2)
  | hashed tag widths fields =>
    simp only [Entry.takes,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at one
    exact fits_words one.2 admits.1 k mem
  | chain first rest =>
    simp only [Entry.takes,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at one
    exact below_words one.2 admits.1 k mem

/-- Which entry a cell is part of, if some state has a value there. -/
private theorem lies (ok : P.housed = true) (h : P.At asked x φ left) (is : φ.state? = some s) {c : Cell}
    (valid : P.layout.Valid c) (known : P.layout.Asked asked c) {T : String} {p : Place}
    (found : (T,p) ∈ P.among c.entry c.field) (some_ : s T (p.part.keys c.keys) ≠ 0) :
    P.Lies asked T (p.part.keys c.keys) (P.layout.slot c) := by
  obtain ⟨mem,here⟩ := Package.among_iff.mp found
  obtain ⟨entry,keys,field⟩ := c
  obtain ⟨rfl,rfl⟩ := here
  obtain ⟨u,there,name,suits⟩ := h.keyed s is T _ some_
  refine ⟨⟨u,there,name,suits.fits ?_⟩,p,mem,keys,rfl,valid,known,rfl⟩
  intro k m
  have owns := P.housed_owns ok mem
  rcases p.part.keys_sub m with sub | ⟨w,lane⟩
  · exact P.owns_words owns valid k sub
  obtain ⟨_,_,one⟩ := List.any_eq_true.mp owns
  simp only [lane,Bool.and_eq_true,decide_eq_true_eq] at one
  exact one.1.2

omit H in
/-- A slot that is not a cell of the storage, or the cell that it is. -/
private theorem cell_of [Hash] (P : Package) (asked : List Bytes) (k : Nat) :
    P.layout.Outside asked k ∨ ∃ c, P.layout.Valid c ∧ P.layout.Asked asked c ∧ P.layout.slot c = k := by
  by_cases out : P.layout.Outside asked k
  · exact .inl out
  obtain ⟨c,h⟩ := Classical.not_forall.mp out
  obtain ⟨valid,h⟩ := Classical.not_imp.mp h
  obtain ⟨known,h⟩ := Classical.not_imp.mp h
  exact .inr ⟨c,valid,known,Classical.not_not.mp h⟩

omit H in
theorem Package.confined (ok : P.housed = true) : P.Confined where
  changes := by
    intro H asked left x y φ ψ s t a b hs ht k moved
    have ra := a.exact hs
    have rb := b.exact ht
    rcases cell_of P asked k with out | ⟨c,valid,known,rfl⟩
    · exact absurd ((rb.rest k out).trans (ra.rest k out).symm) moved
    rw [ra.read valid known,rb.read valid known] at moved
    -- one of the values that live there differs
    obtain ⟨⟨T,p⟩,found,changed⟩ :
        ∃ x ∈ P.among c.entry c.field, s x.1 (x.2.part.keys c.keys) ≠ t x.1 (x.2.part.keys c.keys) :=
      Classical.byContradiction fun none_ => moved <| or_congr fun x m => by
        have same : s x.1 (x.2.part.keys c.keys) = t x.1 (x.2.part.keys c.keys) :=
          Classical.not_not.mp fun ne => none_ ⟨x,m,ne⟩
        rw [same]
    refine ⟨T,p.part.keys c.keys,?_,changed⟩
    -- a value that differs is not zero on one side
    by_cases zero : s T (p.part.keys c.keys) = 0
    · exact lies ok b ht valid known found fun e => changed (zero.trans e.symm)
    · exact lies ok a hs valid known found zero
  values := by
    intro H asked left x φ s a hs k
    have rep := a.exact hs
    rcases cell_of P asked k with out | ⟨c,valid,known,rfl⟩
    · exact .inr (.inr ⟨out,rep.rest k out⟩)
    rw [rep.read valid known]
    by_cases some_ : ∃ x ∈ P.among c.entry c.field, s x.1 (x.2.part.keys c.keys) ≠ 0
    · obtain ⟨⟨T,p⟩,found,value⟩ := some_
      exact .inl ⟨T,p.part.keys c.keys,lies ok a hs valid known found value,value⟩
    · refine .inr (.inl (P.cells_zero fun x m => Classical.not_not.mp fun ne => some_ ⟨x,m,ne⟩))

end Hence.Core
