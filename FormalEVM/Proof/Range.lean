import FormalEVM.Proof.Binary

namespace FormalEVM.Proof
open EVM

/-- A local certificate for a value left on the stack by an arithmetic block.
    Bounds may be proposed by any search procedure. They concern the exact
    source expression on every input, including the ends of the ABI range. -/
structure InRange (x y : Nat) (e : DSL.Expr) (lo hi v : Nat) : Prop where
  meaning : e.eval {args := [x,y]} = some v
  lower : lo ≤ v
  upper : v ≤ hi
  fits : hi < modulus

namespace InRange
variable {x y a b l h r s : Nat} {e f : DSL.Expr}

theorem left (i : Input) : InRange (Proof.x i) (Proof.y i) (.arg 0) 0 (modulus-1) (Proof.x i) :=
  ⟨rfl,Nat.zero_le _,Nat.le_sub_one_of_lt (xWord i),by decide⟩

theorem right (i : Input) : InRange (Proof.x i) (Proof.y i) (.arg 1) 0 (modulus-1) (Proof.y i) :=
  ⟨rfl,Nat.zero_le _,Nat.le_sub_one_of_lt (yWord i),by decide⟩

theorem lit (i : Input) (n : Nat) (bound : n < modulus) :
    InRange (Proof.x i) (Proof.y i) (.lit n) n n n :=
  ⟨rfl,Nat.le_refl _,Nat.le_refl _,bound⟩

theorem word (u : InRange x y e l h a) : a < modulus := Nat.lt_of_le_of_lt u.upper u.fits

theorem finish (u : InRange x y e l h a) : Correct e x y 0 a := by
  simp [Correct, DSL.Expr.output,u.meaning,DSL.Ty.fits,show a < 2^256 from u.word]

theorem add (u : InRange x y e l h a) (v : InRange x y f r s b)
    (bound : h+s < modulus) : InRange x y (.add e f) (l+r) (h+s) ((a+b)%modulus) := by
  have hi := Nat.add_le_add u.upper v.upper
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hi bound)]
  exact ⟨by simp [DSL.Expr.eval,u.meaning,v.meaning],Nat.add_le_add u.lower v.lower,hi,bound⟩

theorem mul (u : InRange x y e l h a) (v : InRange x y f r s b)
    (bound : h*s < modulus) : InRange x y (.mul e f) (l*r) (h*s) ((a*b)%modulus) := by
  have hi := Nat.mul_le_mul u.upper v.upper
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hi bound)]
  exact ⟨by simp [DSL.Expr.eval,u.meaning,v.meaning],Nat.mul_le_mul u.lower v.lower,hi,bound⟩

theorem sub (u : InRange x y e l h a) (v : InRange x y f r s b)
    (bound : s ≤ l) : InRange x y (.sub e f) (l-s) (h-r) ((a+modulus-b)%modulus) := by
  have ok : b ≤ a := Nat.le_trans (Nat.le_trans v.upper bound) u.lower
  have eq : (a+modulus-b)%modulus = a-b := by
    have small := u.word
    rw [show a+modulus-b = a-b+modulus by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  rw [eq]
  exact ⟨by simp [DSL.Expr.eval,u.meaning,v.meaning,ok],by have := u.lower; have := v.upper; omega,
    by have := u.upper; have := v.lower; omega,Nat.lt_of_le_of_lt (Nat.sub_le h r) u.fits⟩

theorem div (u : InRange x y e l h a) (v : InRange x y f r s b)
    (bound : 0 < r) : InRange x y (.div e f) (l/s) (h/r) (a/b) := by
  have ok := Nat.lt_of_lt_of_le bound v.lower
  refine ⟨by simp [DSL.Expr.eval,u.meaning,v.meaning,Nat.ne_of_gt ok],?_,?_,
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) u.fits⟩
  · exact Nat.le_trans (Nat.div_le_div_right u.lower)
      (Nat.div_le_div_left v.upper ok)
  · exact Nat.le_trans (Nat.div_le_div_right u.upper)
      (Nat.div_le_div_left v.lower bound)

theorem checkedAdd (u : InRange x y e l h a) (v : InRange x y f r s b) :
    Correct (.add e f) x y (flag (a > (a+b)%modulus)) ((a+b)%modulus) := by
  have proof := addition u.word v.word
  simpa [Correct,DSL.Expr.output,DSL.Expr.eval,u.meaning,v.meaning] using proof

theorem checkedSub (u : InRange x y e l h a) (v : InRange x y f r s b) :
    Correct (.sub e f) x y (flag (a < (a+modulus-b)%modulus)) ((a+modulus-b)%modulus) := by
  have proof := subtraction u.word v.word
  simpa [Correct,DSL.Expr.output,DSL.Expr.eval,u.meaning,v.meaning] using proof

theorem checkedMul (u : InRange x y e l h a) (v : InRange x y f r s b) :
    Correct (.mul e f) x y ((flag (flag (a = 0) = 0) * (b ^^^ ((a*b)%modulus / a)))%modulus)
      ((a*b)%modulus) := by
  have proof := multiplication (x := a) v.word
  simpa [Correct,DSL.Expr.output,DSL.Expr.eval,u.meaning,v.meaning] using proof

theorem checkedDiv (u : InRange x y e l h a) (v : InRange x y f r s b) :
    Correct (.div e f) x y (flag (b = 0)) (a/b) := by
  have proof := division (y := b) u.word
  simpa [Correct,DSL.Expr.output,DSL.Expr.eval,u.meaning,v.meaning] using proof

end InRange
end FormalEVM.Proof
