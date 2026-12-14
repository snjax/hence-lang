import FormalEVM.Proof.Inventory.Meaning

/- Store one coordinate of a two-field invariant. The other field is recovered
   only on reads and funding checks. The omitted value can initially be nonzero. -/
namespace FormalEVM.Proof.Inventory.Complement
open EVM DSL.Inventory

def Pair (d : Scheme) (kept : String) := d.slots.length = 2 ∧ kept ∈ d.slots

instance (d : Scheme) (kept : String) : Decidable (Pair d kept) := by unfold Pair; infer_instance

def Models (d : Scheme) (kept : String) (s : Storage.State) (st : DSL.State) :=
  s.Valid ∧ Good d st ∧ s.current 0 = get st kept

def Keeps (s t : Storage.State) := t.logs = s.logs ∧ ∀ k, k ≠ 0 → t.current k = s.current k

def rep (d : Scheme) (kept : String) : Representation := ⟨Models d kept,Keeps⟩

def project (total : Nat) (other : Bool) (v : Nat) := if other then total - v else v

def changed (other : Bool) (v n : Nat) := if other then v + n else v - n

def updated (other : Bool) (s : Storage.State) (e : Storage.Env) (n : Nat) :=
  (s.touch 0).store e 0 (changed other (s.current 0) n)

variable {d : Scheme} {kept x y : String} {s : Storage.State} {st : DSL.State}

private theorem Pair.permutation (pair : Pair d kept) (hx : x ∈ d.slots)
    (hy : y ∈ d.slots) (sep : x ≠ y) : d.slots = [x,y] ∨ d.slots = [y,x] := by
  have size := pair.1
  match eq : d.slots with
  | [] | [_] | _::_::_::_ => simp [eq] at size
  | [a,b] =>
    simp [eq] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

theorem bound (pair : Pair d kept) (m : Models d kept s st) : s.current 0 ≤ d.total := by
  have h := get_le st pair.2
  rw [show balance d.slots st = d.total from m.2.1] at h
  rw [m.2.2]
  exact h

theorem projection (pair : Pair d kept) (m : Models d kept s st) (hx : x ∈ d.slots) :
    project d.total (decide (x ≠ kept)) (s.current 0) = get st x := by
  by_cases same : x = kept
  · simp [project,same,m.2.2]
  have sum : balance d.slots st = d.total := m.2.1
  rcases pair.permutation hx pair.2 same with eq|eq <;>
    simp [balance,eq] at sum <;> simp [project,same,m.2.2] <;> omega

theorem determine (pair : Pair d kept) {u : DSL.State} (a : Models d kept s st)
    (b : Models d kept s u) (hx : x ∈ d.slots) : get st x = get u x :=
  (projection pair a hx).symm.trans (projection pair b hx)

theorem changed_eq {n : Nat} (pair : Pair d kept) (m : Models d kept s st) (hx : x ∈ d.slots)
    (hy : y ∈ d.slots) (sep : x ≠ y) :
    changed (decide (x ≠ kept)) (s.current 0) n = get (DSL.Inventory.put st x y n) kept := by
  by_cases same : x = kept
  · subst kept
    simp [changed,m.2.2]
  have mem := pair.2
  have eq : kept = y := by
    rcases pair.permutation hx hy sep with l|l <;> simp [l,Ne.symm same] at mem <;> exact mem
  subst y
  simp [changed,m.2.2,same,get_dst st sep]

theorem preserve {n : Nat} (ok : d.Valid) (pair : Pair d kept) (m : Models d kept s st)
    (hx : x ∈ d.slots) (hy : y ∈ d.slots) (sep : x ≠ y) (funded : n ≤ get st x)
    (e : Storage.Env) :
    Models d kept (updated (decide (x ≠ kept)) s e n) (DSL.Inventory.put st x y n) ∧
    Keeps s (updated (decide (x ≠ kept)) s e n) := by
  have inv := m.2.1.put ok hx hy sep funded
  have val := changed_eq (n := n) pair m hx hy sep
  have fit : changed (decide (x ≠ kept)) (s.current 0) n < modulus :=
    val.symm ▸ inv.fits ok pair.2
  exact ⟨⟨Storage.State.Valid.store (s := s.touch 0) m.1 e 0 fit,inv,
    (Storage.State.store_at _ _ _ _).trans val⟩,rfl,
    fun _ ne => Storage.State.store_other (s.touch 0) e ne⟩

end FormalEVM.Proof.Inventory.Complement
