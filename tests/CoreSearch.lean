import Hence.Core.Exec.Tactic

/-! Which facts the search for a condition reads first. A law can have many parts that need nothing but
the facts about their own numbers, while such a number is the result of a loop with all its facts behind it. -/
open Hence Hence.EVM Hence.Core Hence.Core.Math
open Lean Elab Tactic in
elab "search_arith" : tactic => do
  Hence.Core.Tactic.Undecided.fresh
  Hence.Core.Verify.arith (← getMainGoal); replaceMainGoal []
set_option linter.unusedVariables false
set_option maxRecDepth 10000
section
variable (a b t e i j k x y z D A u v w r p q m c n d g o l : Nat) (_ : o < l) (_ : l < 2^64)
  (_ : 1 ≤ a) (_ : a < 10^6) (_ : 1 ≤ b) (_ : b < 10^6) (_ : 1 ≤ x) (_ : x ≤ 10^15) (_ : 1 ≤ y) (_ : y ≤ 10^15)
  (_ : 1 ≤ z) (_ : z ≤ 10^15) (_ : 1 ≤ D) (_ : D ≤ 2^56)
  (_ : A = if t < e then if a < b then a + (b-a)*(t/2)/(t+1) else a - (a-b)*(t/2)/(t+1) else b)
  (_ : u = if j = 0 then if i = 1 then x + k else x else if i = 0 then z + k else z)
  (_ : v = if j = 0 then if i = 2 then y + k else y else if j = 1 then if i = 2 then y + k else y else if i = 1 then x + k else x)
  (_ : w = u*v % modulus) (_ : w < modulus) (_ : r = A*w % modulus) (_ : r < modulus)
  (_ : p = 27*((3*A % modulus*((u+v) % modulus) % modulus + D) % modulus) % modulus*w % modulus) (_ : p < modulus)
  (_ : q = 81*r % modulus) (_ : q < modulus) (_ : m = q*D % modulus) (_ : m < modulus)
  (_ : c = D*D % modulus*(D*D % modulus) % modulus) (_ : c < modulus)
  (_ : d ≤ 2^112) (_ : Math.Top (Math.Convex.Below ⟨[1,p,q],m,c⟩) d) (_ : g = x*d % modulus) (_ : g < modulus)
include a b t e i j k x y z D A u v w r p q m c n d g o l
set_option maxHeartbeats 8000 in
-- With all that is behind `d` read first, each part takes 1/12 of the effort, and there are more than 12.
example : (n = 0 ∨ 0 < (1+d) % modulus) ∧
    (n = 0 ∨ (1+d) % modulus ≤ n ∨ n < 1+d) ∧
    (n = 0 ∨ 0 < n ∧ d < modulus) ∧
    (n = 0 ∨ d ≤ n ∨ n < d) ∧
    (n = 0 ∨ 1 ≤ (2+d) % modulus) ∧
    (n = 0 ∨ n ≤ d ∨ d < n) ∧
    (n = 0 ∨ d*2 < modulus) ∧
    (n = 0 ∨ 0 < (3+d) % modulus) ∧
    (n = 0 ∨ (3+d) % modulus ≤ n ∨ n < 3+d) ∧
    (n = 0 ∨ (d+4) % modulus = d+4) ∧
    (n = 0 ∨ d+5 < modulus) ∧
    (n = 0 ∨ 0 < d*3+1) ∧
    (n = 0 ∨ n ≤ d+1 ∨ d+1 < n) ∧
    (n = 0 ∨ (d+7) % modulus = 7+d) := by search_arith
-- The next loop starts at a value that the end `hi` of a search over exponents gives. That `hi` is at most 113
-- is a part of the invariant of the search, next to the constraint with all its coefficients.
set_option maxHeartbeats 8000 in
example (lo hi : Nat) (_ : lo < modulus) (_ : hi < modulus) (_ : 1 = (hi+modulus-lo) % modulus)
    (_ : Math.Octave.Inv (Math.Convex.Below ⟨[1,p,q],m,c⟩) 113 lo hi) :
    (if (hi+(modulus-1)) % modulus < 256 then 1 <<< ((hi+(modulus-1)) % modulus) % modulus else 0) ≤ 2^112 := by search_arith
-- The code has tested one product, and the goal is about another one with the same factors. The tested one is not
-- behind the goal.
set_option maxHeartbeats 8000 in
example (f g h s : Nat) (_ : f < modulus) (_ : g < modulus)
    (_ : f = if i = 0 then x - x*k/10^10 else z - z*k/10^10) (_ : g = if i = 1 then y - y*k/10^10 else z - z*k/10^10)
    (_ : h = f*g % modulus) (_ : s = 27*(A*h % modulus) % modulus) (_ : ¬s = 0) :
    1 ≤ g*(f*D % modulus) % modulus := by search_arith
-- Only a test of the sum bounds the amount `f`, and the test does not speak about `f` itself.
set_option maxHeartbeats 8000 in
example (f h : Nat) (_ : f < modulus) (_ : h < modulus)
    (_ : h = f+(x*y+y*z+z*x+a*x+b*y+a*z+b*x+a*y+b*z+x*x+y*y+z*z)) (_ : h ≤ 2^100) :
    f*a % modulus = f*a := by search_arith
end
