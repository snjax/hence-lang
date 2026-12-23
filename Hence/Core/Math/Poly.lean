import Hence.Core.Math.Basic

/-! Convex constraints `p x ≤ m*x + c`. All coefficients are natural, a
negative linear coefficient is written as the slope `m` on the right. -/
namespace Hence.Core.Math

namespace Poly

/-- Value of `[c0,c1,c2,…]` at `x`. -/
def eval : List Nat → Nat → Nat
  | [], _ => 0
  | c :: p, x => c + x * eval p x

/-- Value of the derivative. -/
def deriv : List Nat → Nat → Nat
  | [], _ => 0
  | _ :: p, x => eval p x + x * deriv p x

end Poly

/-- The constraint `p x ≤ m*x + c`. -/
structure Convex where
  p : List Nat
  m : Nat := 0
  c : Nat

namespace Convex
open Poly
variable (f : Convex)

def Below (x : Nat) : Prop := eval f.p x ≤ f.m*x + f.c
instance : DecidablePred f.Below := fun _ => inferInstanceAs (Decidable (_ ≤ _))

/-- Excess of the left side. Positive exactly above the root. -/
def gap (x : Nat) : Nat := eval f.p x - (f.m*x + f.c)
/-- Derivative of the excess. -/
def slope (x : Nat) : Nat := deriv f.p x - f.m
/-- The exact answer of `max ? { p x ≤ m*x + c }`. -/
def root (hi : Nat) : Nat := largest f.Below hi

/-- An acceptable decrement of one Newton round. `safe` says `d ≤ ⌈gap/slope⌉`, which
    alone makes the result exact. It holds for `d = 1`, for a truncated quotient and for
    the classical update with a floor. `fast` is needed for the iteration bound only: the
    relative error of the quotient is at most `1/W`. -/
structure Good (W x d : Nat) : Prop where
  pos : 1 ≤ d
  safe : (d-1) * f.slope x < f.gap x
  fast : f.gap x * W ≤ (d+1) * f.slope x * (W+1)

end Convex
end Hence.Core.Math
