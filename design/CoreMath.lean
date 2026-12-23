import Hence.Core.Math.Poly

/-! OPEN STATEMENTS of the Core solver library. Not part of any Lake target.
Everything ending in `sorry` below is unproved. A statement leaves this file
when its proof enters `Hence/Core/Math`. Names and shapes are the interface. -/
namespace Hence.Core.Math
open Poly

namespace Newton

/-- Majorant of the distance to `root+1` after one round.
    `k` degree, `W` quotient precision, `L ≤ root+1`, `K` is `k-1` if `m = 0`, else `2*(k-1)`. -/
def shrink (k K W L e : Nat) : Nat :=
  min (e-1) (min (1 + e*(K*e*W + 2*(L+e)) / (2*(L+e)*W)) (e+1 - e*W/(k*(W+1))))

def after (g : Nat → Nat) : Nat → Nat → Nat
  | 0, e => e
  | n+1, e => after g n (g e)

/-- Decidable iteration bound over all roots below `2^bits`, for a start
    `x0 ≤ R*(root+1)`. Evaluated by `decide`. -/
def covers (k K W R bits N : Nat) : Bool :=
  (List.range bits).all fun i => after (shrink k K W (2^i)) N ((R-1)*2^(i+1)) == 0

def order (f : Convex) (k : Nat) : Nat := if f.m = 0 then k-1 else 2*(k-1)

/-- Premises of `max ? { p x ≤ m*x + c }` solved from above. -/
structure Ready (f : Convex) (k W R bits N x0 : Nat) : Prop where
  zero : eval f.p 0 ≤ f.c
  degree : 1 ≤ k ∧ f.p.length ≤ k+1
  precision : 0 < W
  top : ∀ z, f.Below z → z ≤ x0
  ratio : x0 ≤ R*(f.root x0 + 1)
  size : x0 ≤ 2^bits
  count : covers k (order f k) W R bits N = true

def Round (f : Convex) (W x x' : Nat) : Prop := ∃ d, f.Good W x d ∧ x' = x - d

/-- Loop: `while p x > m*x + c do x := x - d`. The exit value is the exact maximum. -/
theorem maximum {f : Convex} {k W R bits N x0 : Nat} (h : Ready f k W R bits N x0) :
    ∃ l : Loop f.Below (Round f W) (IsMax f.Below) x0 (N+1),
      ∀ x, l.inv x ↔ f.root x0 ≤ x ∧ x ≤ x0 := sorry

/-- `min ? { m*x + c < p x }`: the same loop, then add one. -/
theorem minimum {f : Convex} {k W R bits N x0 : Nat} (h : Ready f k W R bits N x0) :
    ∃ l : Loop f.Below (Round f W) (fun x => IsMin (fun y => f.m*y + f.c < eval f.p y) (x+1)) x0 (N+1),
      ∀ x, l.inv x ↔ f.root x0 ≤ x ∧ x ≤ x0 := sorry

/-- Any point outside the constraint is a valid start. -/
theorem top_of_above {f : Convex} {x0 : Nat} (zero : eval f.p 0 ≤ f.c) (out : ¬ f.Below x0) :
    ∀ z, f.Below z → z ≤ x0 := sorry

/-- The quotient of truncated operands is an acceptable decrement. -/
theorem quotient {f : Convex} {W s x : Nat} (out : ¬ f.Below x) (zero : eval f.p 0 ≤ f.c)
    (large : s = 0 ∨ W ≤ f.slope x / 2^s) :
    f.Good W x (max 1 (f.gap x / 2^s / (f.slope x / 2^s + if s = 0 then 0 else 1))) := sorry

/-- Largest intermediate values occur at the start. -/
theorem sizes {f : Convex} {x x0 : Nat} (le : x ≤ x0) :
    eval f.p x ≤ eval f.p x0 ∧ deriv f.p x ≤ deriv f.p x0 := sorry

end Newton

namespace Bisect
/-- State `(lo,hi)` with `P lo` and `¬ P hi`. The exit leaves the maximum in `lo`. -/
theorem maximum {P : Nat → Prop} [DecidablePred P] (down : Down P) {lo hi N : Nat}
    (left : P lo) (right : ¬ P hi) (count : hi - lo ≤ 2^N) :
    Nonempty (Loop (fun s : Nat × Nat => s.2 ≤ s.1+1)
      (fun s s' => s' = if P ((s.1+s.2)/2) then ((s.1+s.2)/2,s.2) else (s.1,(s.1+s.2)/2))
      (fun s => IsMax P s.1) (lo,hi) N) := sorry

/-- Bisection on the exponent gives a start within a factor of two. -/
theorem octave {P : Nat → Prop} (down : Down P) {e t : Nat}
    (h : IsMax (fun e => P (2^e)) e) (root : IsMax P t) :
    (∀ z, P z → z ≤ 2^(e+1)) ∧ 2^(e+1) ≤ 2*(t+1) := sorry
end Bisect

/-! ### StableSwap for any number of coins. `a` is amplification times `n^(n-1)` times `n`
(the `Ann` of Curve). `Q = n^n * product`. -/
namespace Stable
def sum : List Nat → Nat := List.foldr (·+·) 0
def product : List Nat → Nat := List.foldr (·*·) 1

/-- `a*S + d ≥ a*d + d^(n+1)/Q` without fractions. -/
def Curve (a n S Q d : Nat) : Prop := d^(n+1) + a*Q*d ≤ (a*S + d)*Q

def dProblem (a : Nat) (xs : List Nat) : Convex :=
  let Q := xs.length^xs.length * product xs
  ⟨0 :: (a-1)*Q :: (List.replicate (xs.length-1) 0 ++ [1]),0,a*sum xs*Q⟩

/-- `rest` are the other reserves, `n = rest.length+1`. -/
def yProblem (a : Nat) (rest : List Nat) (d : Nat) : Convex :=
  let n := rest.length+1
  let Q := n^n * product rest
  ⟨[0,(a*sum rest+d)*Q,a*Q],a*d*Q,d^(n+1)-1⟩

theorem d_iff {a d : Nat} {xs : List Nat} (ha : 0 < a) (hn : xs ≠ []) :
    (dProblem a xs).Below d ↔ Curve a xs.length (sum xs) (xs.length^xs.length * product xs) d := sorry

/-- The sum of the reserves is a valid start, for every number of coins. -/
theorem d_top {a : Nat} {xs : List Nat} (ha : 0 < a) (hn : xs ≠ []) :
    ∀ d, (dProblem a xs).Below d → d ≤ sum xs := sorry

theorem y_iff {a d y : Nat} {rest : List Nat} (hd : 0 < d) :
    ¬ (yProblem a rest d).Below y ↔
      Curve a (rest.length+1) (sum rest+y) ((rest.length+1)^(rest.length+1) * (product rest * y)) d := sorry

/-- The reserve before the trade is a valid start after other reserves grew. -/
theorem y_top {a d y : Nat} {rest more : List Nat} (hd : 0 < d) (len : rest.length = more.length)
    (grow : ∀ i, rest.getD i 0 ≤ more.getD i 0)
    (old : Curve a (rest.length+1) (sum rest+y) ((rest.length+1)^(rest.length+1) * (product rest * y)) d) :
    ∀ z, (yProblem a more d).Below z → z ≤ y := sorry
end Stable
end Hence.Core.Math
