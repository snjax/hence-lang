namespace FormalEVM.DSL.Boundary

/-- The predicate values have the same representation as DSL Boolean expressions.
    Invalid and undefined predicates are never silently interpreted as false. -/
abbrev Test := Nat → Option Nat

def bisect (f : Test) (lo hi : Nat) : Nat → Option Nat
  | 0 => none
  | fuel+1 =>
    if hi ≤ lo + 1 then some hi else
    let mid := (lo + hi) / 2
    match f mid with
    | some 1 => bisect f lo mid fuel
    | some 0 => bisect f mid hi fuel
    | _ => none

def run (f : Test) (hi : Nat) : Option Nat :=
  match f 0 with
  | some 1 => some 0
  | some 0 => if f hi = some 1 then bisect f 0 hi hi else none
  | _ => none

/-- Adjacent sign change. For a monotone predicate this is the least solution. -/
def Crosses (f : Test) (n : Nat) : Prop :=
  f n = some 1 ∧ (n = 0 ∨ f (n-1) = some 0)

def Monotone (f : Test) : Prop := ∀ i j, i ≤ j → f i = some 1 → f j = some 1

def Total (f : Test) : Prop := ∀ n, f n = some 0 ∨ f n = some 1

variable {f : Test} {lo hi fuel n : Nat}

/-- Kernel-checked witness computation. Its implementation is irrelevant to
    the uniqueness proof and need not be reproduced by a backend. -/
private theorem bisect_exists (defined : Total f) (left : f lo = some 0)
    (right : f hi = some 1) (ordered : lo ≤ hi) (enough : hi - lo ≤ fuel) :
    ∃ k, bisect f lo hi fuel = some k ∧ k ≤ hi ∧ Crosses f k := by
  induction fuel generalizing lo hi with
  | zero =>
    have eq : lo = hi := by omega
    subst hi
    rw [left] at right
    contradiction
  | succ fuel ih =>
    have ne : lo ≠ hi := fun h => by rw [h,right] at left; contradiction
    by_cases close : hi ≤ lo+1
    · have adj : hi-1 = lo := by omega
      exact ⟨hi,by simp [bisect,close],Nat.le_refl _,right,.inr (by rw [adj,left])⟩
    rcases defined ((lo+hi)/2) with l | r
    · rw [bisect,ite_eq_right close]
      simp only [l]
      exact ih l right (by omega) (by omega)
    · rw [bisect,ite_eq_right close]
      simp only [r]
      obtain ⟨k,exec,upper,cross⟩ := ih left r (by omega) (by omega)
      exact ⟨k,exec,by omega,cross⟩

theorem run_exists (defined : Total f) (right : f hi = some 1) :
    ∃ k, run f hi = some k ∧ k ≤ hi ∧ Crosses f k := by
  rcases defined 0 with l | r
  · simpa [run,l,right] using bisect_exists defined l right (Nat.zero_le hi) (Nat.le_refl _)
  · exact ⟨0,by simp [run,r],Nat.zero_le _,r,.inl rfl⟩

theorem Crosses.le {k : Nat} (cross : Crosses f n) (mono : Monotone f)
    (ok : f k = some 1) : n ≤ k := by
  by_cases small : k < n
  · have h := mono k (n-1) (by omega) ok
    rcases cross.2 with z | below
    · omega
    · rw [below] at h
      contradiction
  · omega

theorem Crosses.unique {k : Nat} (left : Crosses f n) (right : Crosses f k)
    (mono : Monotone f) : n = k :=
  Nat.le_antisymm (left.le mono right.1) (right.le mono left.1)

theorem run_iff (defined : Total f) (mono : Monotone f) :
    run f hi = some n ↔ n ≤ hi ∧ Crosses f n := by
  by_cases edge : f hi = some 1
  · obtain ⟨k,exec,upper,cross⟩ := run_exists defined edge
    rw [exec,Option.some.injEq]
    exact ⟨fun eq => eq ▸ ⟨upper,cross⟩,fun h => cross.unique h.2 mono⟩
  · have low : f 0 = some 0 := (defined 0).resolve_right fun h => edge (mono 0 hi (by omega) h)
    simp [run,low,edge]
    exact fun upper cross => edge (mono n hi upper cross.1)

end FormalEVM.DSL.Boundary
