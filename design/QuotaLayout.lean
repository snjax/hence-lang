import Quota

/- A concrete word-indexed layout. This layer models reads and writes of
   slots only. It does not model EVM instruction execution, gas or calls. -/
namespace Quota.Layout

abbrev Word := Fin (2^256)
abbrev Store := Word → Word

def version : Word := 0
def limitSlot (a : Account) : Word := ⟨2 + 2*a.key.val, by have := a.key.isLt; omega⟩
def usedSlot (a : Account) : Word := ⟨3 + 2*a.key.val, by have := a.key.isLt; omega⟩

def write (w : Store) (slot : Word) (n : Nat) : Store :=
  fun k => if k = slot then Fin.ofNat _ n else w k

def Limits (w : Store) (m : Map) : Prop := ∀ a, (w (limitSlot a)).val = m a
def Used (w : Store) (m : Map) : Prop := ∀ a, (w (usedSlot a)).val = m a

def Rep (w : Store) : State → Prop
  | .v1 m => (w version).val = 1 ∧ Limits w m ∧ Used w zero
  | .v2 b => (w version).val = 2 ∧ Limits w b.limit ∧ Used w b.used

private theorem limit_ne_version (a : Account) : limitSlot a ≠ version := by
  intro h
  have eq : 2 + 2*a.key.val = 0 := congrArg Fin.val h
  omega

private theorem used_ne_version (a : Account) : usedSlot a ≠ version := by
  intro h
  have eq : 3 + 2*a.key.val = 0 := congrArg Fin.val h
  omega

private theorem separate (a b : Account) : limitSlot a ≠ usedSlot b := by
  intro h
  have eq : 2 + 2*a.key.val = 3 + 2*b.key.val := congrArg Fin.val h
  omega

private theorem limit_inj {a b : Account} (h : limitSlot a = limitSlot b) : a = b := by
  have eq : 2 + 2*a.key.val = 2 + 2*b.key.val := congrArg Fin.val h
  exact Account.mk.injEq _ _ |>.mpr (Fin.ext (by omega : a.key.val = b.key.val))

private theorem used_inj {a b : Account} (h : usedSlot a = usedSlot b) : a = b := by
  have eq : 3 + 2*a.key.val = 3 + 2*b.key.val := congrArg Fin.val h
  exact Account.mk.injEq _ _ |>.mpr (Fin.ext (by omega : a.key.val = b.key.val))

private theorem setCell {n : Nat} (ok : n ≤ cap) (w : Store) (k : Word) :
    (write w k n k).val = n := by
  rw [write, ite_eq_left rfl]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt ok (by decide : cap < 2^256))

def init : Store := write (fun _ => 0) version 1

theorem initial : Rep init (.v1 zero) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro a
    rw [init, write, ite_eq_right (limit_ne_version a)]
    rfl
  · intro a
    rw [init, write, ite_eq_right (used_ne_version a)]
    rfl

theorem setLimit {w : Store} {m : Map} (r : Rep w (.v1 m)) (a : Account) {n : Nat}
    (ok : n ≤ cap) : Rep (write w (limitSlot a) n) (.v1 (assign m a n)) := by
  obtain ⟨tag,limits,fresh⟩ := r
  refine ⟨?_, ?_, ?_⟩
  · rw [write, ite_eq_right (Ne.symm (limit_ne_version a)), tag]
  · intro b
    by_cases h : b = a
    · subst b
      rw [assign, ite_eq_left rfl, setCell ok]
    · rw [assign, ite_eq_right h, write, ite_eq_right (mt limit_inj h), limits b]
  · intro b
    rw [write, ite_eq_right (Ne.symm (separate a b)), fresh b]

-- The upgrade changes one word. Freshness follows from initialization and
-- preservation through *all* V1 transitions, including rejected attempts.
theorem switchVersion {w : Store} {m : Map} (r : Rep w (.v1 m)) :
    Rep (write w version 2) (.v2 (extend m)) ∧
    ∀ k, k ≠ version → write w version 2 k = w k := by
  obtain ⟨_,limits,fresh⟩ := r
  refine ⟨⟨rfl, ?_, ?_⟩, ?_⟩
  · intro a
    rw [write, ite_eq_right (limit_ne_version a), limits a]
    rfl
  · intro a
    rw [write, ite_eq_right (used_ne_version a), fresh a]
    rfl
  · intro k h
    rw [write, ite_eq_right h]

theorem consume {w : Store} {b : Ledger} (r : Rep w (.v2 b)) (a : Account) {n : Nat}
    (ok : n ≤ cap) :
    Rep (write w (usedSlot a) n) (.v2 {b with used := assign b.used a n}) := by
  obtain ⟨tag,limits,used⟩ := r
  refine ⟨?_, ?_, ?_⟩
  · rw [write, ite_eq_right (Ne.symm (used_ne_version a)), tag]
  · intro k
    rw [write, ite_eq_right (separate k a), limits k]
  · intro k
    by_cases h : k = a
    · subst k
      simp [assign, setCell ok]
    · simp only [assign, ite_eq_right h, write, ite_eq_right (mt used_inj h), used k]

end Quota.Layout
