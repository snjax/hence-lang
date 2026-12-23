import Hence.Core.Math.Tangent

/-! Mean inequality from convexity of powers, for any number of terms. -/
namespace Hence.Core.Math
open Poly

/-- Coefficients of `x^n`. -/
def monomial (n : Nat) : List Nat := List.replicate n 0 ++ [1]

theorem eval_monomial (n x : Nat) : eval (monomial n) x = x^n := by
  induction n with
  | zero => simp [monomial,eval]
  | succ n ih =>
    simp only [monomial,List.replicate_succ,List.cons_append,eval] at *
    rw [ih,Nat.pow_succ]; grind

theorem deriv_monomial (n x : Nat) : deriv (monomial (n+1)) x = (n+1)*x^n := by
  induction n with
  | zero => simp [monomial,eval,deriv]
  | succ n ih =>
    have e := eval_monomial (n+1) x
    simp only [monomial,List.replicate_succ,List.cons_append,deriv] at *
    rw [ih,e,Nat.pow_succ]; grind

theorem length_monomial (n : Nat) : (monomial n).length = n+1 := by simp [monomial]

/-- Tangent of `x^(n+1)`. -/
theorem power_tangent (n x z : Nat) : (n+1)*x^n*z ≤ z^(n+1) + n*x^(n+1) := by
  have t := tangent (monomial (n+1)) x z
  rw [eval_monomial,eval_monomial,deriv_monomial] at t
  rw [Nat.pow_succ x] at t ⊢
  grind

def product (xs : List Nat) : Nat := xs.foldr (·*·) 1
def total (xs : List Nat) : Nat := xs.foldr (·+·) 0

theorem mean (xs : List Nat) : xs.length^xs.length * product xs ≤ total xs ^ xs.length := by
  induction xs with
  | nil => simp [product,total]
  | cons y xs ih =>
    change (xs.length+1)^(xs.length+1) * (y*product xs) ≤ (y+total xs)^(xs.length+1)
    generalize product xs = P at *
    generalize total xs = S at *
    generalize xs.length = n at *
    rcases Nat.eq_zero_or_pos n with z | pos
    · subst z
      simp at ih ⊢
      exact Nat.le_trans (Nat.mul_le_mul_left y ih) (by omega)
    have t := power_tangent n ((n+1)*S) (n*(S+y))
    have key : (n+1)^(n+1)*(S^n*y) ≤ n^n*(S+y)^(n+1) := by
      apply Nat.le_of_mul_le_mul_left (c := n) _ pos
      rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow] at t
      rw [Nat.pow_succ (n+1),Nat.pow_succ S,Nat.pow_succ n] at t
      rw [Nat.pow_succ (n+1)]
      generalize (n+1)^n = A at *
      generalize S^n = B at *
      generalize (S+y)^(n+1) = C at *
      generalize n^n = D at *
      grind
    have h := Nat.mul_le_mul_left ((n+1)^(n+1)*y) ih
    apply Nat.le_of_mul_le_mul_left (c := n^n) _ (Nat.pow_pos pos)
    rw [Nat.add_comm y S]
    generalize (n+1)^(n+1) = A at *
    generalize S^n = B at *
    generalize (S+y)^(n+1) = C at *
    generalize n^n = D at *
    grind

end Hence.Core.Math
