import token.Model
namespace Fixed
open ERC20
set_option maxHeartbeats 2000000

theorem one_le (b : Book) {u : List Nat} {s : Nat} (hs : s ∈ u) : bal b s ≤ mass u b := by
  induction u with
  | nil => cases hs
  | cons i u ih =>
    rw [show mass (i::u) b = bal b i + mass u b by simp [mass]]
    rcases List.mem_cons.mp hs with rfl|h
    · omega
    · exact Nat.le_add_left_of_le (ih h)

theorem two_le (b : Book) {u : List Nat} {s d : Nat} (hs : s ∈ u) (hd : d ∈ u) (ne : s ≠ d) :
    bal b s + bal b d ≤ mass u b := by
  induction u with
  | nil => cases hs
  | cons i u ih =>
    rw [show mass (i::u) b = bal b i + mass u b by simp [mass]]
    rcases List.mem_cons.mp hs with rfl|h
    · exact Nat.add_le_add_left (one_le b ((List.mem_cons.mp hd).resolve_left (Ne.symm ne))) _
    rcases List.mem_cons.mp hd with rfl|g
    · have := one_le b h
      omega
    · exact Nat.le_add_left_of_le (ih h g)

theorem one_occ (u : List Nat) (hu : u.Nodup) (a : Nat) :
    occurrences (u.map Protocol.Ref.mk) ⟨a⟩ = if a ∈ u then 1 else 0 := by
  induction u with
  | nil => simp [occurrences]
  | cons i u ih =>
    obtain ⟨hi,hu⟩ := List.nodup_cons.mp hu
    specialize ih hu
    unfold occurrences at *
    simp only [List.map_cons,List.sum_cons,ih,List.mem_cons]
    by_cases h : i = a
    · subst i; simp [credit,hi]
    · simp [credit,h, Ne.symm h]

theorem mass_eq (u : List Nat) (b : Book) :
    issued (u.map Protocol.Ref.mk) (balances b) ↔ mass u b = supply := by
  simp [issued,mass,List.map_map,Function.comp_def,balances]

theorem move_total {u : List Nat} {b b' : Book} {s d n : Nat} (hu : u.Nodup)
    (hs : s ∈ u) (hd : d ∈ u) (w : Well u b)
    (tx : transfer (balances b) (balances b') ⟨s⟩ ⟨d⟩ n) : mass u b' = supply :=
  (mass_eq u b').mp (supply_preserved tx (u.map Protocol.Ref.mk)
    (by rw [one_occ _ hu, ite_eq_left hs]) (by rw [one_occ _ hu, ite_eq_left hd]) ((mass_eq u b).mpr w.total))

theorem rep_put {h : Hash} {u : List Nat} {st : Store} {b : Book}
    (sep : Separated h u) (rep : Represents h u st b) {q : Slot} (hq : used u q) (v : Nat) :
    Represents h u (put st (key h q) v) (put b q v) := by
  intro i hi
  unfold put
  by_cases eq : i = q
  · simp [eq]
  · have ne : key h i ≠ key h q := fun he => eq (sep i q hi hq he)
    simp [ne,eq,rep i hi]

def Local (u : List Nat) (w : Writes) := ∀ p ∈ w, used u p.1

theorem rep_commit {h : Hash} {u : List Nat} {st : Store} {b : Book}
    (sep : Separated h u) (rep : Represents h u st b) {xs : Writes} (loc : Local u xs) :
    Represents h u (commit (key h) st xs) (commit id b xs) := by
  induction xs generalizing st b with
  | nil => exact rep
  | cons p xs ih =>
    exact ih (rep_put sep rep (loc p (by simp)) p.2) (fun q hq => loc q (by simp [hq]))

theorem frame {α : Type} [DecidableEq α] (k : Slot → α) (st : α → Nat) (xs : Writes)
    (q : α) (notHit : ∀ p ∈ xs, q ≠ k p.1) : commit k st xs q = st q := by
  induction xs generalizing st with
  | nil => rfl
  | cons p xs ih =>
    change commit k (put st (k p.1) p.2) xs q = _
    rw [ih _ (fun v hv => notHit v (by simp [hv]))]
    exact ite_eq_right (notHit p (by simp))

theorem issued_initial {u : List Nat} {sender : Nat} (hu : u.Nodup) (hs : sender ∈ u) :
    mass u (put (fun _ => 0) (.balance sender) supply) = supply := by
  have aux (xs : List Nat) (nd : xs.Nodup) :
      mass xs (put (fun _ => 0) (.balance sender) supply) = if sender ∈ xs then supply else 0 := by
    induction xs with
    | nil => simp [mass]
    | cons i xs ih =>
      obtain ⟨hi,ht⟩ := List.nodup_cons.mp nd
      specialize ih ht
      unfold mass at *
      simp only [List.map_cons,List.sum_cons,ih,List.mem_cons]
      by_cases h : i = sender
      · subst i; simp [bal,put,hi]
      · simp [bal,put,h,Ne.symm h]
  rw [aux u hu,ite_eq_left hs]

theorem init_well {u : List Nat} {sender : Nat} (hu : u.Nodup) (hs : sender ∈ u)
    (nz : sender ≠ 0) : Well u (put (fun _ => 0) (.balance sender) supply) where
  total := issued_initial hu hs
  zeroBal := by simp [bal,put,Ne.symm nz]
  bound := by simp [allow,put]
  zeroAllow := by simp [allow,put]
  outside := by
    intro q hq
    have h : q ≠ .balance sender := by rintro rfl; exact hq hs
    exact ite_eq_right h

end Fixed
