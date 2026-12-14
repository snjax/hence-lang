import FormalEVM.Proof.Inventory.Layout
import FormalEVM.IR.Moves

namespace FormalEVM.Proof.Inventory
open EVM IR.Region DSL.Inventory

/-- The frame guarantee also applies to locations which the language does not name. -/
def Keeps (d : Scheme) (slot : String → Nat) (s u : Storage.State) :=
  u.logs = s.logs ∧ ∀ k, (∀ x ∈ d.slots, slot x ≠ k) → u.current k = s.current k

variable {d : Scheme} {slot : String → Nat} {s : Storage.State} {st : DSL.State}
    {x y : String} {n : Nat}

/-- A coordinate can be absent in the physical scheme while still contributing
    to the conserved total of the source scheme. -/
def Within (d phys : Scheme) (slot : String → Nat) (s : Storage.State) (st : DSL.State) :=
  s.Valid ∧ Good d st ∧ ∀ x ∈ phys.slots, s.current (slot x) = get st x

theorem preserveIn {phys : Scheme} (ok : d.Valid) (l : Layout phys slot)
    (m : Within d phys slot s st) (xa : x ∈ d.slots) (ya : y ∈ d.slots)
    (hx : x ∈ phys.slots) (hy : y ∈ phys.slots) (sep : x ≠ y) (funded : n ≤ get st x)
    (e : Storage.Env) :
    Within d phys slot (moved s e (slot x) (slot y) n) (DSL.Inventory.put st x y n) ∧
    Keeps phys slot s (moved s e (slot x) (slot y) n) := by
  have apart : slot x ≠ slot y := fun h => sep (l.separate _ hx _ hy h)
  let t := reduced s e (slot x) n
  have a : t.current (slot x) = get st x - n := by
    unfold t reduced
    rw [Storage.State.store_at,m.2.2 x hx]
  have other {k : Nat} (ne : k ≠ slot x) : t.current k = s.current k := by
    unfold t reduced
    rw [Storage.State.store_other _ _ ne]
    rfl
  have b : t.current (slot y) = get st y := (other (Ne.symm apart)).trans (m.2.2 y hy)
  have fits : s.current (slot x) - n < modulus :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) ((m.2.2 x hx).symm ▸ m.2.1.fits ok xa)
  have valid : t.Valid := Storage.State.Valid.store (s := s.touch (slot x)) m.1 e _ fits
  have room : t.current (slot y) + n < modulus := b.symm ▸ m.2.1.room ok xa ya sep funded
  have keep {k : Nat} (ne : k ≠ slot y) :
      (moved s e (slot x) (slot y) n).current k = t.current k := by
    unfold moved
    rw [Storage.State.store_other _ _ ne]
    rfl
  refine ⟨⟨Storage.State.Valid.store (s := t.touch (slot y)) valid e _ room,
    m.2.1.put ok xa ya sep funded,?_⟩,rfl,?_⟩
  · intro z hz
    by_cases eq : z = x
    · subst z
      rw [keep apart,a,get_src]
    by_cases eq' : z = y
    · subst z
      unfold moved
      rw [Storage.State.store_at,get_dst _ sep,b]
    rw [keep (fun h => eq' (l.separate _ hz _ hy h)),
      other (fun h => eq (l.separate _ hz _ hx h)),m.2.2 z hz,get_other _ eq eq']
  · intro k foreign
    rw [keep (Ne.symm (foreign _ hy)),other (Ne.symm (foreign _ hx))]

theorem preserve (ok : d.Valid) (l : Layout d slot) (m : Models d slot s st)
    (hx : x ∈ d.slots) (hy : y ∈ d.slots) (sep : x ≠ y) (funded : n ≤ get st x)
    (e : Storage.Env) :
    Models d slot (moved s e (slot x) (slot y) n) (DSL.Inventory.put st x y n) ∧
    Keeps d slot s (moved s e (slot x) (slot y) n) :=
  preserveIn ok l m hx hy hx hy sep funded e

end FormalEVM.Proof.Inventory
