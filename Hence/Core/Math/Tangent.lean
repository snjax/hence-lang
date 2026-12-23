import Hence.Core.Math.Poly

/-! Convexity of polynomials with natural coefficients, over `Nat` only. -/
namespace Hence.Core.Math.Poly

theorem eval_mono (p : List Nat) {x y : Nat} (h : x ≤ y) : eval p x ≤ eval p y := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons c p ih => exact Nat.add_le_add_left (Nat.mul_le_mul h ih) c

theorem deriv_mono (p : List Nat) {x y : Nat} (h : x ≤ y) : deriv p x ≤ deriv p y := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons c p ih => exact Nat.add_le_add (eval_mono p h) (Nat.mul_le_mul h ih)

/-- The graph lies above every tangent. -/
theorem tangent (p : List Nat) (x z : Nat) :
    eval p x + deriv p x * z ≤ eval p z + deriv p x * x := by
  induction p with
  | nil => simp [eval,deriv]
  | cons c p ih =>
    simp only [eval,deriv]
    generalize eval p x = a at *
    generalize eval p z = b at *
    generalize deriv p x = d at *
    rcases Nat.le_total x z with h | h
    · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
      have := Nat.mul_le_mul_left (x+u) ih
      grind
    · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
      have := Nat.mul_le_mul_left z ih
      grind

/-- Euler's inequality for degree at most `k`. -/
theorem euler (p : List Nat) {k : Nat} (deg : p.length ≤ k+1) (x : Nat) :
    x * deriv p x ≤ k * eval p x := by
  induction p generalizing k with
  | nil => simp [eval,deriv]
  | cons c p ih =>
    simp only [eval,deriv]
    cases p with
    | nil => simp [eval,deriv]
    | cons b q =>
      obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by simp at deg; omega⟩
      have h := Nat.mul_le_mul_left x (ih (k := j) (by simpa using deg))
      grind

/-- Growth above `z` in terms of the slope at the larger point. -/
theorem growth (p : List Nat) {k : Nat} (deg : p.length ≤ k+1) (z u : Nat) :
    k * eval p z + u * deriv p (z+u) ≤ k * eval p (z+u) := by
  induction p generalizing k with
  | nil => simp [eval,deriv]
  | cons c p ih =>
    simp only [eval,deriv]
    cases p with
    | nil => simp [eval,deriv]
    | cons b q =>
      obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by simp at deg; omega⟩
      have h := ih (k := j) (by simpa using deg)
      have mono := eval_mono (b::q) (Nat.le_add_right z u)
      generalize eval (b::q) (z+u) = a at *
      generalize eval (b::q) z = b at *
      generalize deriv (b::q) (z+u) = d at *
      obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le mono
      have h1 := Nat.mul_le_mul_left z h
      have h2 := Nat.mul_le_mul_left u h
      grind

/-- The same with the secant through zero, needed when a slope is subtracted. -/
theorem growth_tail (c : Nat) (q : List Nat) {j : Nat} (deg : q.length ≤ j+1) (z u : Nat) :
    (j+1) * eval (c::q) z + u * (deriv (c::q) (z+u) + j * eval q z) ≤
      (j+1) * eval (c::q) (z+u) := by
  have h := growth q deg z u
  have mono := eval_mono q (Nat.le_add_right z u)
  simp only [eval,deriv]
  generalize eval q (z+u) = a at *
  generalize eval q z = b at *
  generalize deriv q (z+u) = d at *
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le mono
  have h1 := Nat.mul_le_mul_left z h
  have h2 := Nat.mul_le_mul_left u h
  have h3 : 0 ≤ z*r := Nat.zero_le _
  grind

/-- Second order error of the tangent, relative to the slope. -/
theorem curvature (p : List Nat) {k : Nat} (deg : p.length ≤ k+2) (z u : Nat) :
    2*(z+u) * (u * deriv p (z+u) + eval p z) ≤
      2*(z+u) * eval p (z+u) + k * (u*u) * deriv p (z+u) := by
  induction p generalizing k with
  | nil => simp [eval,deriv]
  | cons c p ih =>
    simp only [eval,deriv]
    cases p with
    | nil => simp [eval,deriv]
    | cons b q =>
      have e := euler (b::q) (k := k) (by simpa using deg) (z+u)
      cases k with
      | zero =>
        have : q = [] := by simpa using deg
        subst this
        simp [eval,deriv]
        grind
      | succ j =>
        have h := ih (k := j) (by simpa using deg)
        have mono := eval_mono (b::q) (Nat.le_add_right z u)
        generalize eval (b::q) (z+u) = a at *
        generalize eval (b::q) z = b at *
        generalize deriv (b::q) (z+u) = d at *
        have h1 := Nat.mul_le_mul_left z h
        have h2 := Nat.mul_le_mul_left (u*u) e
        have h3 : z*(j*(u*u)*d) ≤ (z+u)*(j*(u*u)*d) := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
        grind

end Hence.Core.Math.Poly
