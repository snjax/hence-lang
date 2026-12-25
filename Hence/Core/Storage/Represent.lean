import Hence.Core.Storage.Layout

/-! Physical storage against the logical state, for every hash.

`asked` is any list that contains every preimage hashed during the whole
history. It is fixed in advance, so no lemma has to follow it as it grows. -/
namespace Hence.Core.Storage
open EVM (Bytes Hash modulus)

/-- The storage is exactly this state. Queried cells hold their logical word. A cell whose preimage nobody has
    hashed was never written, so its logical word is still zero.

    A cell is a whole word. So a value of a narrower type fixes the unused bits of its word too: they are zero, and nothing
    can be hidden in them. -/
structure Represents [H : Hash] (L : Layout) (asked : List Bytes)
    (physical : Nat → Nat) (state : Cell → Nat) (left : Nat → Nat := fun _ => 0) : Prop where
  read : ∀ {c}, L.Valid c → L.Asked asked c → physical (L.slot c) = state c
  fresh : ∀ {c}, L.Valid c → ¬ L.Asked asked c → state c = 0
  /-- Every other slot holds what was there before the contract. In a new account it is zero. -/
  rest : ∀ x, L.Outside asked x → physical x = left x

/-- One storage, one state of the cells. -/
theorem Represents.same [H : Hash] {L : Layout} {asked : List Bytes} {physical : Nat → Nat} {s t : Cell → Nat}
    {l m : Nat → Nat} (a : Represents L asked physical s l) (b : Represents L asked physical t m) {c : Cell} (valid : L.Valid c) : s c = t c := by
  by_cases known : L.Asked asked c
  · exact (a.read valid known).symm.trans (b.read valid known)
  · exact (a.fresh valid known).trans (b.fresh valid known).symm

def update (state : Cell → Nat) (c : Cell) (v : Nat) : Cell → Nat :=
  fun d => if d = c then v else state d

@[simp] theorem update_same (state : Cell → Nat) (c : Cell) (v : Nat) :
    update state c v c = v := by simp [update]

theorem update_other {state : Cell → Nat} {c d : Cell} {v : Nat} (h : d ≠ c) :
    update state c v d = state d := by simp [update,h]

variable [H : Hash] {L : Layout} {asked : List Bytes} {physical : Nat → Nat} {state : Cell → Nat} {left : Nat → Nat}

/-- Of what was there before, only the slots outside of the cells matter. -/
theorem Represents.trade (rep : Represents L asked physical state left) {before : Nat → Nat} {old : Cell → Nat}
    {l : Nat → Nat} (first : Represents L asked before old left) (other : Represents L asked before old l) :
    Represents L asked physical state l :=
  ⟨rep.read,rep.fresh,fun x out => (rep.rest x out).trans ((first.rest x out).symm.trans (other.rest x out))⟩

theorem Represents.empty : Represents L asked (fun _ => 0) (fun _ => 0) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

/-- An SSTORE at the slot of a queried cell changes exactly that cell. -/
theorem Represents.write (wf : L.WellFormed) (safe : ¬ Collides H L.fieldBits asked)
    (rep : Represents L asked physical state left) {c : Cell} (vc : L.Valid c) (ac : L.Asked asked c)
    (v : Nat) :
    Represents L asked (fun x => if x = L.slot c then v else physical x) (update state c v) left := by
  refine ⟨?_,?_,fun x out => (ite_eq_right fun e => out c vc ac e.symm).trans (rep.rest x out)⟩
  · intro d vd ad
    by_cases h : d = c
    · subst h; simp
    · rw [update_other h,ite_eq_right (mt (Layout.slot_inj wf safe vd vc ad ac) h)]
      exact rep.read vd ad
  · intro d vd ad
    rw [update_other (fun h : d = c => ad (h ▸ ac))]
    exact rep.fresh vd ad

theorem Represents.store (wf : L.WellFormed) (safe : ¬ Collides H L.fieldBits asked)
    {s : EVM.Storage.State} {e : EVM.Storage.Env}
    (rep : Represents L asked s.current state left) {c : Cell} (vc : L.Valid c) (ac : L.Asked asked c)
    (v : Nat) :
    Represents L asked (s.store e (L.slot c) v).current (update state c v) left :=
  rep.write wf safe vc ac v

/-- Reads and writes of a finished run, latest first. The empty list is an
    untouched storage. -/
theorem Represents.writes (wf : L.WellFormed) (safe : ¬ Collides H L.fieldBits asked)
    (rep : Represents L asked physical state left) (ws : List (Cell × Nat))
    (ok : ∀ w ∈ ws, L.Valid w.1 ∧ L.Asked asked w.1) :
    Represents L asked
      (ws.foldr (fun w s => fun x => if x = L.slot w.1 then w.2 else s x) physical)
      (ws.foldr (fun w s => update s w.1 w.2) state) left := by
  induction ws with
  | nil => exact rep
  | cons w ws ih =>
    have here := ok w (List.mem_cons_self ..)
    exact (ih fun x hx => ok x (List.mem_cons_of_mem _ hx)).write wf safe here.1 here.2 w.2

end Hence.Core.Storage
