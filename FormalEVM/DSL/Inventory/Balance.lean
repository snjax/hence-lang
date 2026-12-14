import FormalEVM.DSL.Inventory.Core

namespace FormalEVM.DSL.Inventory

variable {d : Scheme} {s : State} {x y z : String} {n : Nat}

theorem sum_eval (xs : List String) (ctx : Context) :
    (sumExpr xs).eval ctx = some (balance xs ctx.read) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (Expr.add (.scalar x) (sumExpr xs)).eval ctx = _
    simp [Expr.eval, ih, balance, get]

theorem good_iff : d.contract.invariant s ↔ Good d s := by
  simp [Contract.invariant, Scheme.contract, Invariant.holdsAt, Expr.eval, sum_eval, Good]
  <;> split <;> simp_all

theorem initial_good (d : Scheme) : Good d (init d) := rfl

theorem get_le (s : State) {xs : List String} (hx : x ∈ xs) : get s x ≤ balance xs s := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    change _ ≤ get s z + balance zs s
    rcases List.mem_cons.mp hx with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem Good.fits (inv : Good d s) (ok : d.Valid) (hx : x ∈ d.slots) : get s x < 2^256 :=
  Nat.lt_of_le_of_lt (get_le s hx) (by rw [show balance d.slots s = d.total from inv]; exact ok.bound)

@[simp] theorem get_src (s : State) (x y : String) (n : Nat) :
    get (put s x y n) x = get s x - n := by simp [get, put]

theorem get_dst (s : State) (h : x ≠ y) (n : Nat) :
    get (put s x y n) y = get s y + n := by simp [get, put, Ne.symm h]

theorem get_other (s : State) (hx : z ≠ x) (hy : z ≠ y) (n : Nat) :
    get (put s x y n) z = get s z := by simp [get, put, hx, hy]

theorem frame {k : Key} (hx : k ≠ .scalar x) (hy : k ≠ .scalar y) :
    put s x y n k = s k := by simp [put, hx, hy]

/-- A partial enumeration gains exactly the incoming amount and loses exactly
    the outgoing amount. The two occurrences cancel in the complete list. -/
theorem balance_put (xs : List String) (unique : xs.Nodup)
    (sep : x ≠ y) (funded : n ≤ get s x) :
    balance xs (put s x y n) + (if x ∈ xs then n else 0) =
    balance xs s + (if y ∈ xs then n else 0) := by
  induction xs with
  | nil => simp [balance]
  | cons z zs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    specialize ih rest
    change get (put s x y n) z + balance zs (put s x y n) + _ = get s z + balance zs s + _
    by_cases zx : z = x
    · subst z
      simp only [get_src, List.mem_cons, true_or, ite_true, Ne.symm sep, false_or, fresh, ite_false] at ih ⊢
      omega
    by_cases zy : z = y
    · subst z
      simp only [get_dst s sep, List.mem_cons, true_or, ite_true, sep, false_or, fresh, ite_false] at ih ⊢
      omega
    simp only [get_other s zx zy, List.mem_cons, Ne.symm zx, Ne.symm zy, false_or]
    omega

theorem Good.put (inv : Good d s) (ok : d.Valid)
    (hx : x ∈ d.slots) (hy : y ∈ d.slots) (sep : x ≠ y) (funded : n ≤ get s x) :
    Good d (Inventory.put s x y n) := by
  have h := balance_put d.slots ok.distinct sep funded
  rw [ite_eq_left hx, ite_eq_left hy] at h
  exact (Nat.add_right_cancel h).trans inv

theorem Good.after (inv : Good d s) (ok : d.Valid)
    (hx : x ∈ d.slots) (hy : y ∈ d.slots) (sep : x ≠ y) (amount : Nat) (static : Bool) :
    Good d (Inventory.after s x y amount static) := by
  unfold Inventory.after
  split
  · split
    · exact inv
    · exact inv.put ok hx hy sep ‹_›
  · exact inv

theorem Good.room (inv : Good d s) (ok : d.Valid) (hx : x ∈ d.slots) (hy : y ∈ d.slots)
    (sep : x ≠ y) (funded : n ≤ get s x) : get s y + n < 2^256 := by
  rw [← get_dst s sep n]
  exact (inv.put ok hx hy sep funded).fits ok hy

@[simp] theorem Entry.method_name (m : Entry) : m.method.name = m.name := by
  cases m with | mk name op => cases op <;> rfl

private theorem lookup {m : Entry} {ms : List Entry} (h : m ∈ ms)
    (unambiguous : (ms.map Entry.name).Nodup) :
    (ms.map Entry.method).find? (fun method => method.name == m.name) = some m.method := by
  induction ms with
  | nil => contradiction
  | cons e es ih =>
    rw [List.map_cons, List.nodup_cons] at unambiguous
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have ne : e.name ≠ m.name := fun he =>
        unambiguous.1 (List.mem_map.mpr ⟨m,h,he.symm⟩)
      simp [ne,ih h unambiguous.2]

theorem Scheme.Valid.find (ok : d.Valid) {m : Entry} (h : m ∈ d.methods) :
    d.contract.method m.name = some m.method :=
  lookup h ok.names

end FormalEVM.DSL.Inventory
