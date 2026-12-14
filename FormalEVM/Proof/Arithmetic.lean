import FormalEVM.DSL.Pure
import FormalEVM.EVM.Replay

/- Equalities at the word / unbounded arithmetic boundary. Only this layer
   needs to consider machine overflow and EVM division by zero. -/
namespace FormalEVM.Proof
open EVM

theorem advance {code : Bytes} {i : Input} {f : Frame} {g n paid : Nat} {fr : Frame}
   (h : step code i f = .next g fr) (bound : ¬(g = 0 ∨ fr.stack.length > 1024)) :
   replay code i (n+1) paid f = replay code i n (paid+g) fr := by
  simp only [replay, h, ite_eq_right bound]

theorem halt {code : Bytes} {i : Input} {f : Frame} {g n paid : Nat} {r : Bool} {data : Bytes}
   (h : step code i f = .halt g r data) :
   replay code i (n+1) paid f = some ⟨paid+g,r,data⟩ := by
  simp only [replay, h]

theorem xor_zero (a b : Nat) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    calc
      a = (a ^^^ b) ^^^ b := by simp [Nat.xor_assoc]
      _ = b := by simp [h]
  · rintro rfl
    simp

theorem flag_zero (p : Prop) [Decidable p] : flag p = 0 ↔ ¬ p := by
  by_cases h : p <;> simp [flag,h]

/-- This check relates both the value and the domain of an expression. -/
def Correct (e : DSL.Expr) (x y bad result : Nat) : Prop :=
  e.output .uint {args := [x,y]} = if bad = 0 then some result else none

theorem addition {x y : Nat} (hx : x < modulus) (hy : y < modulus) :
    Correct (.add (.arg 0) (.arg 1)) x y
      (flag (x > (x+y)%modulus)) ((x+y)%modulus) := by
  unfold Correct
  simp only [DSL.Expr.output, DSL.Expr.eval, DSL.Ty.fits, List.getElem?_cons_zero,
    List.getElem?_cons_succ, bind, Option.bind, pure, decide_eq_true_eq]
  by_cases h : x + y < modulus
  · rw [Nat.mod_eq_of_lt h]
    simp [flag_zero, h, modulus] at *
  · have e : (x+y)%modulus = x+y-modulus := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have k : x > x+y-modulus := by omega
    rw [e]
    simp [flag,k,show ¬ x+y < 2^256 from h]

theorem subtraction {x y : Nat} (hx : x < modulus) (hy : y < modulus) :
    Correct (.sub (.arg 0) (.arg 1)) x y
      (flag (x < (x+modulus-y)%modulus)) ((x+modulus-y)%modulus) := by
  unfold Correct
  by_cases h : y ≤ x
  · have fit : x-y < 2^256 := Nat.lt_of_le_of_lt (Nat.sub_le x y) hx
    have e : (x+modulus-y)%modulus = x-y := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    simp [DSL.Expr.output, DSL.Expr.eval, DSL.Ty.fits, h,e,flag,fit]
  · have e := Nat.mod_eq_of_lt (show x+modulus-y < modulus from by omega)
    have k : x < x+modulus-y := by omega
    simp [DSL.Expr.output, DSL.Expr.eval, DSL.Ty.fits,h,e,flag,k]

theorem division {x y : Nat} (hx : x < modulus) :
    Correct (.div (.arg 0) (.arg 1)) x y (flag (y = 0)) (x/y) := by
  have h : x/y < 2^256 := Nat.lt_of_le_of_lt (Nat.div_le_self x y) hx
  unfold Correct
  by_cases hy : y = 0 <;> simp [DSL.Expr.output, DSL.Expr.eval, DSL.Ty.fits, flag, hy,h]

theorem multiplication {x y : Nat} (hy : y < modulus) :
    Correct (.mul (.arg 0) (.arg 1)) x y
      ((flag (flag (x = 0) = 0) * (y ^^^ ((x*y)%modulus / x)))%modulus)
      ((x*y)%modulus) := by
  unfold Correct
  by_cases hx : x = 0
  · subst x
    simp [DSL.Expr.output, DSL.Expr.eval, DSL.Ty.fits, flag]
  have pos := Nat.pos_of_ne_zero hx
  have r : (x*y)%modulus < modulus := Nat.mod_lt _ (by decide)
  have bound : y ^^^ ((x*y)%modulus / x) < modulus :=
    Nat.xor_lt_two_pow hy (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) r)
  by_cases h : x*y < modulus
  · simp [DSL.Expr.output, DSL.Expr.eval, DSL.Ty.fits, Nat.mod_eq_of_lt h,
      Nat.mul_div_cancel_left y pos, show x*y < 2^256 from h]
  · have ne : y ≠ (x*y)%modulus / x := by
      intro he
      have t := Nat.mul_div_le ((x*y)%modulus) x
      rw [← he] at t
      exact h (Nat.lt_of_le_of_lt t r)
    simp [DSL.Expr.output, DSL.Expr.eval, DSL.Ty.fits, flag,hx,Nat.mod_eq_of_lt bound,
      xor_zero,ne,show ¬x*y < 2^256 from h]

end FormalEVM.Proof
