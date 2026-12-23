import Hence.Core.Exec.Goal

/-! What `Package.housed` is for: the storage of a contract has a cell for every entry of every table. -/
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

theorem lookup_mem {α : Type} {l : List (String × α)} {n : String} {v : α} (h : l.lookup n = some v) : (n,v) ∈ l := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    simp only [List.lookup] at h
    split at h
    · next e => cases h; rw [eq_of_beq e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem same_place {α β : Type} {l : List (α × β)} (own : (l.map (·.2)).Nodup) {x y : α × β} (hx : x ∈ l) (hy : y ∈ l)
    (e : x.2 = y.2) : x = y := by
  induction l with
  | nil => cases hx
  | cons z l ih =>
    simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and] at own
    rcases List.mem_cons.mp hx with rfl | h <;> rcases List.mem_cons.mp hy with rfl | h'
    · rfl
    · exact absurd e.symm (own.1 _ h')
    · exact absurd e (own.1 _ h)
    · exact ih own.2 h h'

/-- For every table of the specification and all keys of the right types, the storage has a cell of its own, and
`Stands` says what is in it. -/
theorem Package.housed_cell {P : Package} (ok : P.housed = true) {t : Spec.Table} (mem : t ∈ P.spec.tables) :
    ∃ p, P.places.lookup t.name = some p ∧ ∀ ks, ks.length = t.keys.length →
      (∀ x ∈ ks.zip t.keys, x.1 < x.2.bound.getD modulus) →
      P.layout.Valid ⟨p.entry,ks,p.field⟩ ∧ ∀ s, P.cells s ⟨p.entry,ks,p.field⟩ = s t.name ks := by
  simp only [Package.housed,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨_,own⟩,all⟩ := ok
  have here := all t mem
  rw [Option.any_eq_true] at here
  obtain ⟨p,look,here⟩ := here
  rw [Option.any_eq_true] at here
  obtain ⟨e,at_,house⟩ := here
  refine ⟨p,look,fun ks len small => ⟨⟨e,at_,?_⟩,fun s => ?_⟩⟩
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
    have member := lookup_mem look
    cases found : P.places.find? (fun q => q.2.entry = p.entry ∧ q.2.field = p.field) with
    | none => exact absurd (List.find?_eq_none.mp found _ member) (by simp)
    | some q =>
      have same := List.find?_some found
      simp only [decide_eq_true_eq] at same
      have q' : q.2 = p := by obtain ⟨_,⟨_,_⟩⟩ := q; cases p; simp_all
      have : q = (t.name,p) := by
        exact same_place own (List.mem_of_find?_eq_some found) member q'
      subst this
      rfl

end Hence.Core
