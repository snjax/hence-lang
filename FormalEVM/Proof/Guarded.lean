import FormalEVM.Proof.Range

namespace FormalEVM.Proof
open EVM

/-- Intermediate validity is defined by the mathematical expression before
    applying an ABI bound. A word-sized answer is needed only on success. -/
structure Guarded (x y : Nat) (e : DSL.Expr) (bad a : Nat) : Prop where
  eval : e.eval {args := [x,y]} = if bad = 0 then some a else none
  word : a < modulus

namespace Guarded
variable {x y a b p q l h : Nat} {e f : DSL.Expr}

theorem plain (u : InRange x y e l h a) : Guarded x y e 0 a :=
  ⟨u.meaning,u.word⟩

theorem finish (u : Guarded x y e p a) : Correct e x y p a := by
  by_cases good : p = 0 <;>
    simp [Correct,DSL.Expr.output,u.eval,good,DSL.Ty.fits,show a < 2^256 from u.word]

theorem sub (u : Guarded x y e p a) (v : Guarded x y f q b) :
    Guarded x y (.sub e f) ((p ||| q) ||| flag (a < (a+modulus-b)%modulus))
      ((a+modulus-b)%modulus) := by
  refine ⟨?_,Nat.mod_lt _ (by decide)⟩
  have ha := u.word
  have hb := v.word
  by_cases h : b ≤ a
  · have eq : (a+modulus-b)%modulus = a-b := by
      rw [show a+modulus-b = a-b+modulus by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    by_cases hp : p = 0 <;> by_cases hq : q = 0 <;>
      simp [DSL.Expr.eval,u.eval,v.eval,hp,hq,Nat.or_eq_zero_iff,h,eq,flag_zero]
  · have eq : (a+modulus-b)%modulus = a+modulus-b := Nat.mod_eq_of_lt (by omega)
    have lt : a < a+modulus-b := by omega
    by_cases hp : p = 0 <;> by_cases hq : q = 0 <;>
      simp [DSL.Expr.eval,u.eval,v.eval,hp,hq,Nat.or_eq_zero_iff,h,eq,flag_zero,lt]

theorem div (u : Guarded x y e p a) (v : Guarded x y f q b) :
    Guarded x y (.div e f) ((p ||| q) ||| flag (b = 0)) (a/b) := by
  refine ⟨?_,Nat.lt_of_le_of_lt (Nat.div_le_self _ _) u.word⟩
  by_cases hp : p = 0 <;> by_cases hq : q = 0 <;>
    simp [DSL.Expr.eval,u.eval,v.eval,hp,hq,Nat.or_eq_zero_iff,flag_zero]

theorem divPos (u : Guarded x y e p a) (v : InRange x y f l h b) (pos : 0 < l) :
    Guarded x y (.div e f) p (a/b) := by
  have nz := Nat.ne_of_gt (Nat.lt_of_lt_of_le pos v.lower)
  simpa [flag,nz] using div u (plain v)

-- These overflow checks are justified only at the ABI boundary.
theorem add (u : Guarded x y e p a) (v : Guarded x y f q b) :
    Correct (.add e f) x y ((q ||| p) ||| flag (a > (a+b)%modulus)) ((a+b)%modulus) := by
  have proof := addition u.word v.word
  by_cases hp : p = 0 <;> by_cases hq : q = 0 <;>
    simp [Correct,DSL.Expr.output,DSL.Expr.eval,u.eval,v.eval,hp,hq,Nat.or_eq_zero_iff] at proof ⊢
  exact proof

theorem mul (u : Guarded x y e p a) (v : Guarded x y f q b) :
    Correct (.mul e f) x y ((p ||| q) |||
      ((flag (flag (a = 0) = 0) * (b ^^^ ((a*b)%modulus / a)))%modulus)) ((a*b)%modulus) := by
  have proof := multiplication (x := a) v.word
  by_cases hp : p = 0 <;> by_cases hq : q = 0 <;>
    simp [Correct,DSL.Expr.output,DSL.Expr.eval,u.eval,v.eval,hp,hq,Nat.or_eq_zero_iff] at proof ⊢
  exact proof

end Guarded
end FormalEVM.Proof
