import Hence.Core.Tactic

/-! Conditions of unrelated contracts through the one tactic `core_arith`. No case has a lemma of
its own. The last part has false conditions: there the answer must be a counterexample. -/
open Hence.EVM Hence.Core.Math
set_option linter.unusedVariables false
set_option maxRecDepth 10000
namespace Hence.Core.Tactic.Tests

/-! A proportional withdrawal rounded up to whole units still leaves a positive
net reserve after a capped fee. This rules out the zero-divisor branch. -/

example (x y a b z w r : Nat) (hb : b < a) (h : x ≠ 0) (h' : r ≤ 5000)
    (hz : z = (1000*x + 1000*(x*((y*(a-b)+(a-b)-1)/a)))/(1+y))
    (hw : w = if z < x * 1000 then x*1000 - z else z - x*1000)
    (hf : x*1000 - 3*r/8*w/10000 = 0) : False := by core_arith

/-! Products with a bounded sum. -/

example (l r : Nat) (h : l+r ≤ 100) : r*l ≤ 2500 := by core_arith
example (l r : Nat) (h : l+r ≤ 100) : l*r ≤ 2500 := by core_arith
example (l r : Nat) (h : l+r ≤ 101) : r*l ≤ 2550 := by core_arith
example (l r w : Nat) (hl : l < modulus) (hr : r < modulus) (h : ¬100 < l+r) (hw : w = r*l % modulus) :
  w ≤ 2500 := by core_arith

/-! MUL and MULMOD can swap operands. The high word may only be known to vanish
after both remainders have been seen. A deferred comparison must be retried then. -/

example (x y lo residue : Nat) (_ : x < modulus) (_ : y < modulus)
    (_ : lo = y*x % modulus) (_ : residue = x*y % (modulus-1)) (_ : x*y/modulus = 0) :
    lo = x*y ∧ residue = lo % (modulus-1) := by core_arith

-- Without the high-word check, the low word can wrap.
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (x y lo residue : Nat) (_ : x < modulus) (_ : y < modulus)
    (_ : lo = y*x % modulus) (_ : residue = x*y % (modulus-1)) :
    lo = x*y ∧ residue = lo % (modulus-1) := by core_arith

/-! Loops of other compilers, which have no solver of their own: a bisection that ends with two neighbours, and a search
for the highest bit that halves one word and counts in another. -/

example (y a b : Nat) (_ : y ≤ 2^100) (_ : a < modulus) (_ : y < a*a) (_ : b*b ≤ y) (_ : b < a)
  (_ : (a+modulus-b)%modulus ≤ 1) : IsMax (fun n => n*n ≤ y) b := by core_arith
example (x w : Nat) (_ : 0 < x) (_ : x < modulus) (_ : 2^w ≤ x) (_ : x < (1+1)*2^w) :
  IsMax (fun n => 2^n ≤ x) w := by core_arith
example (x w v u : Nat) (_ : x < modulus) (_ : w ≤ 255) (_ : 1 < v) (_ : v*2^w ≤ x) (_ : u = v/2) :
  u*2^((1+w)%modulus) ≤ x := by core_arith
example (x w v u : Nat) (_ : x < modulus) (_ : w ≤ 255) (_ : 1 < v) (_ : x < (v+1)*2^w) (_ : u = v/2) :
  x < (u+1)*2^((1+w)%modulus) := by core_arith
example (a n i s : Nat) (_ : a ≤ 10^18) (_ : n ≤ 60) (_ : i < n) (_ : a*2^i = s) : a*2^((1+i)%modulus) = s*2 := by core_arith
example (x w v : Nat) (_ : x < modulus) (_ : w < 256) (_ : 1 < v) (_ : v*2^w ≤ x) : v/2*2^((w+1)%modulus) ≤ x := by core_arith
example : IsMax (fun n => 2^n ≤ 1) 0 := by core_arith
example (x w v : Nat) (_ : w < 256) (_ : 2^w ≤ x) (_ : v*2^w ≤ x) : (1+w)%modulus ≤ x+1 := by core_arith

/-! The same bisection in a loop with a fixed number of rounds. The way between the ends stays a whole number. -/

example (lo hi i : Nat) (_ : i < 51) (_ : hi ≤ 2^51) (_ : hi = lo + 2^(51-i)) :
  hi = (lo+hi)/2 + 2^(51-(1+i)) := by core_arith
example (lo hi i : Nat) (_ : i < 51) (_ : hi ≤ 2^51) (_ : hi = lo + 2^(51-i)) :
  ((lo+hi)%modulus)>>>1 = lo + 2^(51-(1+i)%modulus) := by core_arith

/-! The code chooses between two words without a jump, more often than the search may split. -/

example (c0 c1 c2 c3 c4 c5 b p q v : Nat) (_ : b < 2^200) (_ : p < 2^200)
    (_ : q*(((flag (c0 = 0) * (b ^^^ p)) ^^^ p) + ((flag (c1 = 0) * (b ^^^ p)) ^^^ p) +
      ((flag (c2 = 0) * (b ^^^ p)) ^^^ p) + ((flag (c3 = 0) * (b ^^^ p)) ^^^ p) +
      ((flag (c4 = 0) * (b ^^^ p)) ^^^ p) + ((flag (c5 = 0) * (b ^^^ p)) ^^^ p)) ≤ v) :
    q*((if c0 = 0 then b else p) + (if c1 = 0 then b else p) + (if c2 = 0 then b else p) +
      (if c3 = 0 then b else p) + (if c4 = 0 then b else p) + (if c5 = 0 then b else p)) ≤ v := by core_arith

/-! The code tests a product and its high word against the amount paid. -/

example (c p v w7 w8 : Nat) (hc : c < modulus) (hp : p < modulus) (hv : v < modulus)
  (h7 : w7 = c*p % (modulus-1)) (h8 : w8 = c*p % modulus) (e : v = c*p)
  (h : ¬(((w7 + modulus - w8) % modulus + modulus - if w7 < w8 then 1 else 0) % modulus = 0 ∧ v ^^^ w8 = 0)) :
  False := by core_arith

/-! A price that must not fall, where the new number of shares is known only through a sum. -/

example (H I J u a b : Nat) (g : a*(I+1) < (b+1)*(H+1)) (h : b*(H+1) ≤ a*(I+1)) (e : I + (u+b) = J + u)
  (h1 : H < modulus) (h2 : I < modulus) (h3 : H + a < modulus) (h4 : J < modulus) (e1 : u + b ≤ J) (e2 : u ≤ I) :
  (H+1)*(J+1) ≤ (H+a+1)*(I+1) := by core_arith

/-! A sum of products is zero, so each of them is, one factor of each, and every multiple of it. -/

example (a b c x : Nat) (h : ¬c*(a*b)*(c+(a+b)) = 0)
    (g : c*(a*b)*(c+(a+b)) < 1 + (2*(c*(a*(b*x))) + x*(x*(x*x)))) :
  0 < 2*(c*(a*b)) + 4*(x*(x*x)) := by core_arith
example (a b c x : Nat) (hc : c ≤ 10^30) (ha : a ≤ 10^30) (hb : b ≤ 10^30)
    (h : modulus ≤ c*(a*b)*(c+(a+b)) ∨ (¬c = 0 ∧ ¬a = 0 ∧ ¬b = 0) ∧ ¬ c+(a+b) = 0) :
  ¬ x*(x*x)*2 + c*(a*b) = 0 := by core_arith

/-! The same products in another order cancel. -/

example (a b c n x : Nat) (h : 0 < x) :
  (n + modulus*(x*(2*(c*(a*b)) - c*(a*b)*2)))/(x + modulus*(2*(c*(a*b)) - c*(a*b)*2)) = n/x := by core_arith

/-! The remainder of a long number by a word. The code computes the high word of the divisor and finds
it zero: this test comes first in the context, and only its operation tells what it is about. The
divisor is positive because a sum of products cannot be zero. -/

example (P x n h l d t w28 w29 a z m s r c p q k : Nat) (hx : x ≤ 2^104) (hP : P ≤ 2^299) (hn : n < 2*P*x + x*(x*(x*x)))
  (lt : t < modulus) (e0 : t = 0) (h28 : w28 = 2*(P + 2*(x*(x*x))) % modulus) (e1 : t = 2*(P + 2*(x*(x*x)))/modulus)
  (hl : l = n % modulus) (hh : h = n/modulus)
  (hz : z = if w28 = 0 then 0 else (modulus-1) % w28) (ha : a = if w28 = 0 then 0 else (z+1) % modulus % w28)
  (hm : m = if w28 = 0 then 0 else h*a % w28) (hk : k = if w28 = 0 then 0 else l % w28)
  (hp : p = w28*(if (w28 + modulus - m) % modulus ≤ k then 1 else 0) % modulus)
  (hq : q = ((m+k) % modulus + modulus - p) % modulus) :
  q = n % (2*P + 4*(x*(x*x))) := by core_arith

/-! The same for any two words and any divisor. The compiler picks the order of the factors of MULMOD, so both have to
be recognised. -/

example (h l d x a m k p q : Nat) (hh : h < modulus) (hl : l < modulus) (hd : d < modulus) (pos : 0 < d)
  (hx : x = if d = 0 then 0 else (modulus-1) % d) (ha : a = if d = 0 then 0 else (x+1) % modulus % d)
  (hm : m = if d = 0 then 0 else h*a % d) (hk : k = if d = 0 then 0 else l % d)
  (hp : p = d*(if (d + modulus - m) % modulus ≤ k then 1 else 0) % modulus)
  (hq : q = ((m+k) % modulus + modulus - p) % modulus) :
  q = (modulus*h+l) % d := by core_arith

example (h l d x a m k p q : Nat) (hh : h < modulus) (hl : l < modulus) (hd : d < modulus) (pos : 0 < d)
  (hx : x = if d = 0 then 0 else (modulus-1) % d) (ha : a = if d = 0 then 0 else (x+1) % modulus % d)
  (hm : m = if d = 0 then 0 else a*h % d) (hk : k = if d = 0 then 0 else l % d)
  (hp : p = d*(if (d + modulus - m) % modulus ≤ k then 1 else 0) % modulus)
  (hq : q = ((m+k) % modulus + modulus - p) % modulus) :
  q = (modulus*h+l) % d := by core_arith

/-! A round of Newton for `D^4 + 2*P*D ≥ (a+b+c)*P` with numbers of two words. The step is a division of
such a number by the slope, which the code first finds to be a word. That it is not zero and that the
quotient is a word follow only from the shape of the equation. -/

set_option maxHeartbeats 1000000 in
example (a b c w1 w2 w3 w4 w5 w6 w7 w8 w9 w18 w25 w26 w27 w28 w29 w30 w31 w32 w33 w34 w35 w36 w37 w38 w39 w40 w41 w42 w43 w44 w45 w46 w47 w48 w49 w50 w51 w52 w53 w54 w55 w56 w57 w58 : Nat)
    (h0 : w25 < modulus) (h1 : w1 = c) (h2 : w2 = a) (h3 : w3 = b) (h4 : w4 = w2 * w3 % modulus) (h5 : w5 = w1 * w4 % (modulus-1))
    (h6 : w6 = w1 * w4 % modulus) (h7 : w7 = (w1 + (w2 + w3) % modulus) % modulus * w6 % modulus)
    (h8 : w8 = (w1 + (w2 + w3) % modulus) % modulus * (((w5 + modulus - w6) % modulus + modulus - if w5 < w6 then 1 else 0) % modulus) % modulus)
    (h9 : w9 = (w1 + (w2 + w3) % modulus) % modulus * w6 % (modulus-1))
    (h10 : ¬((((w9 + modulus - w7) % modulus + modulus - if w9 < w7 then 1 else 0) % modulus + w8) % modulus = 0 ∧ ¬(¬w7 = 0 ∧ (((w9 + modulus - w7) % modulus + modulus - if w9 < w7 then 1 else 0) % modulus + w8) % modulus = 0)))
    (h11 : w18 = w6 * 2 % (modulus-1)) (h12 : w25 ≤ 2^104)
    (h13 : Math.Top ({p := [1, w6 <<< 1 % modulus + (((w18 + modulus - w6 <<< 1 % modulus) % modulus + modulus - if w18 < w6 <<< 1 % modulus then 1 else 0) % modulus + (((w5 + modulus - w6) % modulus + modulus - if w5 < w6 then 1 else 0) % modulus) <<< 1 % modulus) % modulus * modulus, 0, 0, 1], c := w7 + (((w9 + modulus - w7) % modulus + modulus - if w9 < w7 then 1 else 0) % modulus + w8) % modulus * modulus} : Convex).Below w25)
    (h14 : w26 = w25 * w25 % modulus) (h15 : w27 = w26 * w25 % (modulus-1)) (h16 : w28 = w25 * w26 % modulus)
    (h17 : w29 = w25 * (((((w27 + modulus - w28) % modulus + modulus - if w27 < w28 then 1 else 0) % modulus + (((w18 + modulus - w6 <<< 1 % modulus) % modulus + modulus - if w18 < w6 <<< 1 % modulus then 1 else 0) % modulus + (((w5 + modulus - w6) % modulus + modulus - if w5 < w6 then 1 else 0) % modulus) <<< 1 % modulus) % modulus) % modulus + if (w28 + w6 <<< 1 % modulus) % modulus < w28 then 1 else 0) % modulus) % modulus)
    (h18 : w30 = (w28 + w6 <<< 1 % modulus) % modulus * w25 % (modulus-1)) (h19 : w31 = w25 * ((w28 + w6 <<< 1 % modulus) % modulus) % modulus)
    (h20 : ¬w32 = 0)
    (h21 : w32 = ((if ((if (w31 + 1) % modulus < w31 then 1 else 0) + (((w30 + modulus - w31) % modulus + modulus - if w30 < w31 then 1 else 0) % modulus + w29) % modulus) % modulus = (((w9 + modulus - w7) % modulus + modulus - if w9 < w7 then 1 else 0) % modulus + w8) % modulus then 1 else 0) &&& if w7 < (w31 + 1) % modulus then 1 else 0) ||| if (((w9 + modulus - w7) % modulus + modulus - if w9 < w7 then 1 else 0) % modulus + w8) % modulus < ((if (w31 + 1) % modulus < w31 then 1 else 0) + (((w30 + modulus - w31) % modulus + modulus - if w30 < w31 then 1 else 0) % modulus + w29) % modulus) % modulus then 1 else 0)
    (h22 : w33 = w28 * 2 % (modulus-1)) (h23 : w34 = (w28 <<< 1 % modulus + w6) % modulus * 2 % (modulus-1)) (h24 : w35 = 0)
    (h25 : w35 = (((w34 + modulus - ((w28 <<< 1 % modulus + w6) % modulus) <<< 1 % modulus) % modulus + modulus - if w34 < ((w28 <<< 1 % modulus + w6) % modulus) <<< 1 % modulus then 1 else 0) % modulus + (((if (w28 <<< 1 % modulus + w6) % modulus < w28 <<< 1 % modulus then 1 else 0) + (((w5 + modulus - w6) % modulus + modulus - if w5 < w6 then 1 else 0) % modulus + (((w33 + modulus - w28 <<< 1 % modulus) % modulus + modulus - if w33 < w28 <<< 1 % modulus then 1 else 0) % modulus + (((w27 + modulus - w28) % modulus + modulus - if w27 < w28 then 1 else 0) % modulus) <<< 1 % modulus) % modulus) % modulus) % modulus) <<< 1 % modulus) % modulus)
    (h26 : w36 = if ((w28 <<< 1 % modulus + w6) % modulus) <<< 1 % modulus = 0 then 0 else (modulus-1) % (((w28 <<< 1 % modulus + w6) % modulus) <<< 1 % modulus))
    (h27 : w37 = if ((w28 <<< 1 % modulus + w6) % modulus) <<< 1 % modulus = 0 then 0 else (1 + w36) % modulus % (((w28 <<< 1 % modulus + w6) % modulus) <<< 1 % modulus))
    (h28 : w38 = if ((w28 <<< 1 % modulus + w6) % modulus) <<< 1 % modulus = 0 then 0 else ((((if (w31 + 1) % modulus < w31 then 1 else 0) + (((w30 + modulus - w31) % modulus + modulus - if w30 < w31 then 1 else 0) % modulus + w29) % modulus) % modulus + modulus - (((w9 + modulus - w7) % modulus + modulus - if w9 < w7 then 1 else 0) % modulus + w8) % modulus) % modulus + modulus - if (w31 + 1) % modulus < w7 then 1 else 0) % modulus * w37 % (((w28 <<< 1 % modulus + w6) % modulus) <<< 1 % modulus))
    (h29 : w39 = if ((w28 <<< 1 % modulus + w6) % modulus) <<< 1 % modulus = 0 then 0 else ((w31 + 1) % modulus + modulus - w7) % modulus % (((w28 <<< 1 % modulus + w6) % modulus) <<< 1 % modulus))
    (h30 : w40 = (((w28 <<< 1 % modulus + w6) % modulus) <<< 1 % modulus * if (((w28 <<< 1 % modulus + w6) % modulus) <<< 1 % modulus + modulus - w38) % modulus ≤ w39 then 1 else 0) % modulus)
    (h31 : w41 = ((w28 <<< 1 % modulus + w6) % modulus) <<< 1 % modulus / (((w28 <<< 1 % modulus + w6) % modulus) <<< 1 % modulus &&& (modulus - ((w28 <<< 1 % modulus + w6) % modulus) <<< 1 % modulus) % modulus))
    (h32 : w42 = (modulus - (((w28 <<< 1 % modulus + w6) % modulus) <<< 1 % modulus &&& (modulus - ((w28 <<< 1 % modulus + w6) % modulus) <<< 1 % modulus) % modulus)) % modulus / (((w28 <<< 1 % modulus + w6) % modulus) <<< 1 % modulus &&& (modulus - ((w28 <<< 1 % modulus + w6) % modulus) <<< 1 % modulus) % modulus))
    (h33 : w43 = (1 + w42) % modulus * ((((((if (w31 + 1) % modulus < w31 then 1 else 0) + (((w30 + modulus - w31) % modulus + modulus - if w30 < w31 then 1 else 0) % modulus + w29) % modulus) % modulus + modulus - (((w9 + modulus - w7) % modulus + modulus - if w9 < w7 then 1 else 0) % modulus + w8) % modulus) % modulus + modulus - if (w31 + 1) % modulus < w7 then 1 else 0) % modulus + modulus - if ((w31 + 1) % modulus + modulus - w7) % modulus < ((w38 + w39) % modulus + modulus - w40) % modulus then 1 else 0) % modulus) % modulus)
    (h34 : w44 = w41 * 3 % modulus) (h35 : w45 = (2 ^^^ w44) * w41 % modulus) (h36 : w46 = ((2+modulus) - w45) % modulus * (2 ^^^ w44) % modulus)
    (h37 : w47 = w46 * w41 % modulus) (h38 : w48 = ((2+modulus) - w47) % modulus * w46 % modulus) (h39 : w49 = w48 * w41 % modulus)
    (h40 : w50 = ((2+modulus) - w49) % modulus * w48 % modulus) (h41 : w51 = w50 * w41 % modulus)
    (h42 : w52 = ((2+modulus) - w51) % modulus * w50 % modulus) (h43 : w53 = w52 * w41 % modulus)
    (h44 : w54 = ((2+modulus) - w53) % modulus * w52 % modulus) (h45 : w55 = w54 * w41 % modulus)
    (h46 : w56 = w54 * (((2+modulus) - w55) % modulus) % modulus)
    (h47 : w57 = (((w31 + 1) % modulus + modulus - w7) % modulus + modulus - ((w38 + w39) % modulus + modulus - w40) % modulus) % modulus / (((w28 <<< 1 % modulus + w6) % modulus) <<< 1 % modulus &&& (modulus - ((w28 <<< 1 % modulus + w6) % modulus) <<< 1 % modulus) % modulus))
    (h48 : w58 = (w57 ||| w43) * w56 % modulus) (h49 : c ≤ 10^30) (h50 : b ≤ 10^30) (h51 : a ≤ 10^30) :
  (Math.Top ({p := [1, w6 <<< 1 % modulus + (((w18 + modulus - w6 <<< 1 % modulus) % modulus + modulus - if w18 < w6 <<< 1 % modulus then 1 else 0) % modulus + (((w5 + modulus - w6) % modulus + modulus - if w5 < w6 then 1 else 0) % modulus) <<< 1 % modulus) % modulus * modulus, 0, 0, 1], c := w7 + (((w9 + modulus - w7) % modulus + modulus - if w9 < w7 then 1 else 0) % modulus + w8) % modulus * modulus} : Convex).Below ((w25 + modulus - ((if w58 = 0 then 1 else 0) + w58) % modulus) % modulus) ∧ Math.Newton.left ({p := [1, w6 <<< 1 % modulus + (((w18 + modulus - w6 <<< 1 % modulus) % modulus + modulus - if w18 < w6 <<< 1 % modulus then 1 else 0) % modulus + (((w5 + modulus - w6) % modulus + modulus - if w5 < w6 then 1 else 0) % modulus) <<< 1 % modulus) % modulus * modulus, 0, 0, 1], c := w7 + (((w9 + modulus - w7) % modulus + modulus - if w9 < w7 then 1 else 0) % modulus + w8) % modulus * modulus} : Convex) 4 3 (2^64) ((w25 + modulus - ((if w58 = 0 then 1 else 0) + w58) % modulus) % modulus) < Math.Newton.left ({p := [1, w6 <<< 1 % modulus + (((w18 + modulus - w6 <<< 1 % modulus) % modulus + modulus - if w18 < w6 <<< 1 % modulus then 1 else 0) % modulus + (((w5 + modulus - w6) % modulus + modulus - if w5 < w6 then 1 else 0) % modulus) <<< 1 % modulus) % modulus * modulus, 0, 0, 1], c := w7 + (((w9 + modulus - w7) % modulus + modulus - if w9 < w7 then 1 else 0) % modulus + w8) % modulus * modulus} : Convex) 4 3 (2^64) w25) ∧ (w25 + modulus - ((if w58 = 0 then 1 else 0) + w58) % modulus) % modulus ≤ 2^104 := by core_arith

/-! Checks, fees, shares and packed fields. -/

-- token
example (q a b s : Nat) (hq : q < modulus) (ha : a < modulus) (hs : s < modulus) (hb : b < modulus)
  (inv : q + b ≤ s) (h : flag (q < a) = 0) : (q + modulus - a) % modulus = q - a := by core_arith
example (q a b s : Nat) (hq : q < modulus) (ha : a < modulus) (hs : s < modulus) (hb : b < modulus)
  (inv : q + b ≤ s) (h : flag (q < a) = 0) :
  (b + a) % modulus = b + a ∧ (q + modulus - a) % modulus + (b+a)%modulus = q + b := by core_arith
example (x a : Nat) (hx : x < modulus) (ha : a < modulus) (h : flag ((x+a)%modulus < x) = 0) :
  (x+a)%modulus = x + a ∧ x + a < modulus := by core_arith
example (x a : Nat) (hx : x < modulus) (ha : a < modulus) (h : flag (flag ((x+a)%modulus < x) = 0) = 0) :
  ¬ x + a < modulus := by core_arith
-- fee
example (g f a u : Nat) (hf : f ≤ 5*10^9) (ha : a ≤ 10^10) (hu : 1 ≤ u) (hg : g ≤ 10^30) :
  let charge := (g*f%modulus)/10^10
  (g + modulus - charge)%modulus = g - g*f/10^10 ∧
  charge*a%modulus/10^10/u ≤ charge ∧ (g-charge)/u + charge*a/10^10/u ≤ g := by core_arith
-- product
example (x y s : Nat) (hx : x < modulus) (hy : y < modulus) (h : ((x*y%(modulus-1) + modulus - x*y%modulus)%modulus + modulus -
      flag (x*y%(modulus-1) < x*y%modulus))%modulus = 0) : x*y%modulus = x*y := by core_arith
-- constant product
example (x y s b : Nat) (hx : 0 < x) (hy : 0 < y) (hs : 0 < s) :
  IsMax (fun b => b * (1000*x + 997*s) ≤ 997 * s * y) (997*s*y/(1000*x+997*s)) := by core_arith
example (x y b : Nat) (hx : 0 < x) (hy : 0 < y) (hs : 0 < b) (h : b < y) :
  IsMin (fun s => b * (1000*x + 997*s) ≤ 997 * s * y) (1000*x*b/(997*(y-b)) + flag (1000*x*b%(997*(y-b)) ≠ 0)) := by core_arith

-- overflow test of a product through a division
example (a b : Nat) (ha : a < modulus) (hb : b < modulus)
  (h : flag (b = 0) ||| flag (a*b%modulus/b = a) ≠ 0) : a*b%modulus = a*b := by core_arith
-- the same with the factor on the left, as the legacy code generator of solc compares, and with names for the words
example (a b p q : Nat) (_ : a < modulus) (_ : b < modulus) (_ : p = a*b%modulus) (_ : q = p/b) (_ : ¬(¬a = q ∧ ¬b = 0)) :
  b*a < modulus := by core_arith
-- the quotient is never one too small, with or without an overflow
example (a b p q : Nat) (_ : a < modulus) (_ : b < modulus) (_ : p = a*b%modulus) (_ : q = p/b) (_ : ¬(¬a = q+1 ∧ ¬b = 0)) :
  b*a < modulus := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (a b p q : Nat) (_ : a < modulus) (_ : b < modulus) (_ : p = a*b%modulus) (_ : q = p/b) (_ : ¬(¬a = q ∧ ¬b = 2)) :
  b*a < modulus := by core_arith
-- with another number the product can be too large, as for a = 2 and b = 2^255
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (a b p q : Nat) (_ : a < modulus) (_ : b < modulus) (_ : p = a*b%modulus) (_ : q = p/b) (_ : ¬(¬a = q+2 ∧ ¬b = 0)) :
  b*a < modulus := by core_arith
-- the same through the largest factor that fits, as solc compares before 0.8.19
example (a b q : Nat) (_ : a < modulus) (_ : b < modulus) (_ : q = (modulus-1)/a) (_ : ¬(¬a = 0 ∧ q < b)) : a*b < modulus := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (a b q : Nat) (_ : a < modulus) (_ : b < modulus) (_ : q = (modulus-1)/a) (_ : ¬(¬a = 0 ∧ q+1 < b)) : a*b < modulus := by core_arith
-- liquidity: proportional withdrawal
example (r1 r2 b S : Nat) (h1 : r1 ≤ 10^30) (h2 : r2 ≤ 10^18) (hb : b < modulus) (hS : S < modulus) (hS0 : 0 < S)
  (cap : S ≤ 10^31) (h : flag (S < b) = 0) :
  r1*b%modulus/S = r1*b/S ∧ (r1 + modulus - r1*b%modulus/S)%modulus = r1 - r1*b/S ∧ r1 - r1*b/S ≤ 10^30 := by core_arith
-- vault shares: rounding down on mint never dilutes
example (A S d : Nat) (hA : 0 < A) (hS : 0 < S) (h1 : A < 2^112) (h2 : S < 2^112) (h3 : d < 2^112) :
  let m := d*S%modulus/A
  m = d*S/A ∧ (S + m)%modulus = S + d*S/A ∧ (S + m) * A ≤ (A + d) * S := by core_arith
-- interest
example (p r t : Nat) (hp : p < 2^128) (hr : r ≤ 10^18) (ht : t < 2^32) :
  (p + p*r%modulus/10^18*t%modulus)%modulus = p + p*r/10^18*t := by core_arith
-- constant product: K does not fall
example (x y dx : Nat) (hx : 0 < x) (h1 : x < 2^112) (h2 : y < 2^112) (h3 : dx < 2^112) :
  let out := dx*997%modulus*y%modulus/(x*1000%modulus + dx*997%modulus)%modulus
  out ≤ y ∧ x*y ≤ (x+dx)*(y-out) := by core_arith
-- packed fields
example (w v : Nat) (hw : w < modulus) (hv : v < 2^112) :
  let new := (w &&& (2^256-1 - (2^112-1)*2^112)) ||| (if 112 < 256 then (v <<< 112)%modulus else 0)
  (new >>> 112) &&& (2^112-1) = v ∧ new &&& (2^112-1) = w &&& (2^112-1) ∧ new >>> 224 = w >>> 224 := by core_arith
-- a packed field at the lowest bits: nothing is left below the hole (Pepe's `setRule`)
example (w v : Nat) (hw : w < modulus) (hv : v < 2^160) :
  let new := (w &&& (2^256-1 - (2^160-1)*2^0)) ||| v
  new &&& (2^160-1) = v ∧ new >>> 160 = w >>> 160 := by core_arith
-- product of three words in two limbs
example (x y z : Nat) (hx : x ≤ 10^30) (hy : y ≤ 10^30) (hz : z ≤ 10^30) (h : z ≠ 0) :
  (x*y%modulus)*z/modulus < modulus ∧ x*y%modulus*z = x*y*z ∧ 3*x*y%modulus = 3*x*y := by core_arith
-- comparison of two products with double words
example (a b c d : Nat) (ha : a < modulus) (hb : b < modulus) (hc : c < modulus) (hd : d < modulus) :
  (flag (a*b/modulus < c*d/modulus) ||| (flag (a*b/modulus = c*d/modulus) &&& flag (flag (c*d%modulus < a*b%modulus) = 0)) ≠ 0)
   ↔ a*b ≤ c*d := by core_arith

/-! Numbers in two and three words. -/

-- sum of double words
example (a0 a1 b0 b1 : Nat) (h0 : a0 < modulus) (h1 : a1 < modulus) (h2 : b0 < modulus) (h3 : b1 < modulus) (h4 : a0+modulus*a1+(b0+modulus*b1) < modulus*modulus) :
  ((a0 + b0) % modulus) + modulus*((((a1 + b1) % modulus) + (flag (((a0 + b0) % modulus) < a0))) % modulus) = a0+modulus*a1+(b0+modulus*b1) := by core_arith

-- x*y*z in two words
example (x y z : Nat) (h0 : x < modulus) (h1 : y < modulus) (h2 : z < modulus) (h3 : x*y*z < modulus*modulus) :
  ((((x * y) % modulus) * z) % modulus) = x*y*z % modulus ∧ (((((((((x * y) % modulus) * z % (modulus-1)) + modulus - ((((x * y) % modulus) * z) % modulus)) % modulus) + modulus - (flag ((((x * y) % modulus) * z % (modulus-1)) < ((((x * y) % modulus) * z) % modulus)))) % modulus) + (((((((x * y % (modulus-1)) + modulus - ((x * y) % modulus)) % modulus) + modulus - (flag ((x * y % (modulus-1)) < ((x * y) % modulus)))) % modulus) * z) % modulus)) % modulus) = x*y*z / modulus := by core_arith

-- x*y*z*w in two words
example (x y z w : Nat) (h0 : x ≤ 10^30) (h1 : y ≤ 10^30) (h2 : z ≤ 4*10^30) (h3 : w ≤ 4*10^30) :
  ((((((x * y) % modulus) * z) % modulus) * w) % modulus) = x*y*z*w % modulus ∧ (((((((((((x * y) % modulus) * z) % modulus) * w % (modulus-1)) + modulus - ((((((x * y) % modulus) * z) % modulus) * w) % modulus)) % modulus) + modulus - (flag ((((((x * y) % modulus) * z) % modulus) * w % (modulus-1)) < ((((((x * y) % modulus) * z) % modulus) * w) % modulus)))) % modulus) + (((((((((((x * y) % modulus) * z % (modulus-1)) + modulus - ((((x * y) % modulus) * z) % modulus)) % modulus) + modulus - (flag ((((x * y) % modulus) * z % (modulus-1)) < ((((x * y) % modulus) * z) % modulus)))) % modulus) + (((((((x * y % (modulus-1)) + modulus - ((x * y) % modulus)) % modulus) + modulus - (flag ((x * y % (modulus-1)) < ((x * y) % modulus)))) % modulus) * z) % modulus)) % modulus) * w) % modulus)) % modulus) = x*y*z*w / modulus := by core_arith

-- x*y*z in three words
example (x y z : Nat) (h0 : x < modulus) (h1 : y < modulus) (h2 : z < modulus) :
  ((((x * y) % modulus) * z) % modulus) = x*y*z % modulus ∧ (((((((((x * y) % modulus) * z % (modulus-1)) + modulus - ((((x * y) % modulus) * z) % modulus)) % modulus) + modulus - (flag ((((x * y) % modulus) * z % (modulus-1)) < ((((x * y) % modulus) * z) % modulus)))) % modulus) + (((((((x * y % (modulus-1)) + modulus - ((x * y) % modulus)) % modulus) + modulus - (flag ((x * y % (modulus-1)) < ((x * y) % modulus)))) % modulus) * z) % modulus)) % modulus) = x*y*z / modulus % modulus ∧ ((((((((((((x * y % (modulus-1)) + modulus - ((x * y) % modulus)) % modulus) + modulus - (flag ((x * y % (modulus-1)) < ((x * y) % modulus)))) % modulus) * z % (modulus-1)) + modulus - (((((((x * y % (modulus-1)) + modulus - ((x * y) % modulus)) % modulus) + modulus - (flag ((x * y % (modulus-1)) < ((x * y) % modulus)))) % modulus) * z) % modulus)) % modulus) + modulus - (flag (((((((x * y % (modulus-1)) + modulus - ((x * y) % modulus)) % modulus) + modulus - (flag ((x * y % (modulus-1)) < ((x * y) % modulus)))) % modulus) * z % (modulus-1)) < (((((((x * y % (modulus-1)) + modulus - ((x * y) % modulus)) % modulus) + modulus - (flag ((x * y % (modulus-1)) < ((x * y) % modulus)))) % modulus) * z) % modulus)))) % modulus) + (flag ((((((((((x * y) % modulus) * z % (modulus-1)) + modulus - ((((x * y) % modulus) * z) % modulus)) % modulus) + modulus - (flag ((((x * y) % modulus) * z % (modulus-1)) < ((((x * y) % modulus) * z) % modulus)))) % modulus) + (((((((x * y % (modulus-1)) + modulus - ((x * y) % modulus)) % modulus) + modulus - (flag ((x * y % (modulus-1)) < ((x * y) % modulus)))) % modulus) * z) % modulus)) % modulus) < (((((((x * y % (modulus-1)) + modulus - ((x * y) % modulus)) % modulus) + modulus - (flag ((x * y % (modulus-1)) < ((x * y) % modulus)))) % modulus) * z) % modulus)))) % modulus) = x*y*z/modulus/modulus := by core_arith

-- difference of products
example (x y u v : Nat) (h0 : x < modulus) (h1 : y < modulus) (h2 : u < modulus) (h3 : v < modulus) (h4 : u*v ≤ x*y) :
  ((((x * y) % modulus) + modulus - ((u * v) % modulus)) % modulus) = (x*y-u*v) % modulus ∧ (((((((((x * y % (modulus-1)) + modulus - ((x * y) % modulus)) % modulus) + modulus - (flag ((x * y % (modulus-1)) < ((x * y) % modulus)))) % modulus) + modulus - (((((u * v % (modulus-1)) + modulus - ((u * v) % modulus)) % modulus) + modulus - (flag ((u * v % (modulus-1)) < ((u * v) % modulus)))) % modulus)) % modulus) + modulus - (flag (((x * y) % modulus) < ((u * v) % modulus)))) % modulus) = (x*y-u*v) / modulus := by core_arith

-- compare products
example (x y u v : Nat) (h0 : x < modulus) (h1 : y < modulus) (h2 : u < modulus) (h3 : v < modulus) :
  ((flag ((((((x * y % (modulus-1)) + modulus - ((x * y) % modulus)) % modulus) + modulus - (flag ((x * y % (modulus-1)) < ((x * y) % modulus)))) % modulus) < (((((u * v % (modulus-1)) + modulus - ((u * v) % modulus)) % modulus) + modulus - (flag ((u * v % (modulus-1)) < ((u * v) % modulus)))) % modulus))) ||| ((flag ((((((x * y % (modulus-1)) + modulus - ((x * y) % modulus)) % modulus) + modulus - (flag ((x * y % (modulus-1)) < ((x * y) % modulus)))) % modulus) = (((((u * v % (modulus-1)) + modulus - ((u * v) % modulus)) % modulus) + modulus - (flag ((u * v % (modulus-1)) < ((u * v) % modulus)))) % modulus))) &&& (flag (((x * y) % modulus) < ((u * v) % modulus))))) ≠ 0 ↔ x*y < u*v := by core_arith

-- level of three coins
example (x y z A D : Nat) (h0 : x ≤ 10^24) (h1 : y ≤ 10^24) (h2 : z ≤ 10^24) (h3 : A ≤ 10^6) (h4 : D ≤ 3*10^24) :
  (flag (((flag ((((((((((((3 * A) % modulus) * ((((x + y) % modulus) + z) % modulus)) % modulus) + D) % modulus) * ((27 * ((((x * y) % modulus) * z) % modulus)) % modulus) % (modulus-1)) + modulus - ((((((((3 * A) % modulus) * ((((x + y) % modulus) + z) % modulus)) % modulus) + D) % modulus) * ((27 * ((((x * y) % modulus) * z) % modulus)) % modulus)) % modulus)) % modulus) + modulus - (flag ((((((((3 * A) % modulus) * ((((x + y) % modulus) + z) % modulus)) % modulus) + D) % modulus) * ((27 * ((((x * y) % modulus) * z) % modulus)) % modulus) % (modulus-1)) < ((((((((3 * A) % modulus) * ((((x + y) % modulus) + z) % modulus)) % modulus) + D) % modulus) * ((27 * ((((x * y) % modulus) * z) % modulus)) % modulus)) % modulus)))) % modulus) < (((((((((((((((D * D) % modulus) * D) % modulus) * D % (modulus-1)) + modulus - ((((((D * D) % modulus) * D) % modulus) * D) % modulus)) % modulus) + modulus - (flag ((((((D * D) % modulus) * D) % modulus) * D % (modulus-1)) < ((((((D * D) % modulus) * D) % modulus) * D) % modulus)))) % modulus) + (((((((((D * D) % modulus) * D % (modulus-1)) + modulus - ((((D * D) % modulus) * D) % modulus)) % modulus) + modulus - (flag ((((D * D) % modulus) * D % (modulus-1)) < ((((D * D) % modulus) * D) % modulus)))) % modulus) * D) % modulus)) % modulus) + (((((((((3 * A) % modulus) * D) % modulus) * ((27 * ((((x * y) % modulus) * z) % modulus)) % modulus) % (modulus-1)) + modulus - ((((((3 * A) % modulus) * D) % modulus) * ((27 * ((((x * y) % modulus) * z) % modulus)) % modulus)) % modulus)) % modulus) + modulus - (flag ((((((3 * A) % modulus) * D) % modulus) * ((27 * ((((x * y) % modulus) * z) % modulus)) % modulus) % (modulus-1)) < ((((((3 * A) % modulus) * D) % modulus) * ((27 * ((((x * y) % modulus) * z) % modulus)) % modulus)) % modulus)))) % modulus)) % modulus) + (flag (((((((((D * D) % modulus) * D) % modulus) * D) % modulus) + ((((((3 * A) % modulus) * D) % modulus) * ((27 * ((((x * y) % modulus) * z) % modulus)) % modulus)) % modulus)) % modulus) < ((((((D * D) % modulus) * D) % modulus) * D) % modulus)))) % modulus))) ||| ((flag ((((((((((((3 * A) % modulus) * ((((x + y) % modulus) + z) % modulus)) % modulus) + D) % modulus) * ((27 * ((((x * y) % modulus) * z) % modulus)) % modulus) % (modulus-1)) + modulus - ((((((((3 * A) % modulus) * ((((x + y) % modulus) + z) % modulus)) % modulus) + D) % modulus) * ((27 * ((((x * y) % modulus) * z) % modulus)) % modulus)) % modulus)) % modulus) + modulus - (flag ((((((((3 * A) % modulus) * ((((x + y) % modulus) + z) % modulus)) % modulus) + D) % modulus) * ((27 * ((((x * y) % modulus) * z) % modulus)) % modulus) % (modulus-1)) < ((((((((3 * A) % modulus) * ((((x + y) % modulus) + z) % modulus)) % modulus) + D) % modulus) * ((27 * ((((x * y) % modulus) * z) % modulus)) % modulus)) % modulus)))) % modulus) = (((((((((((((((D * D) % modulus) * D) % modulus) * D % (modulus-1)) + modulus - ((((((D * D) % modulus) * D) % modulus) * D) % modulus)) % modulus) + modulus - (flag ((((((D * D) % modulus) * D) % modulus) * D % (modulus-1)) < ((((((D * D) % modulus) * D) % modulus) * D) % modulus)))) % modulus) + (((((((((D * D) % modulus) * D % (modulus-1)) + modulus - ((((D * D) % modulus) * D) % modulus)) % modulus) + modulus - (flag ((((D * D) % modulus) * D % (modulus-1)) < ((((D * D) % modulus) * D) % modulus)))) % modulus) * D) % modulus)) % modulus) + (((((((((3 * A) % modulus) * D) % modulus) * ((27 * ((((x * y) % modulus) * z) % modulus)) % modulus) % (modulus-1)) + modulus - ((((((3 * A) % modulus) * D) % modulus) * ((27 * ((((x * y) % modulus) * z) % modulus)) % modulus)) % modulus)) % modulus) + modulus - (flag ((((((3 * A) % modulus) * D) % modulus) * ((27 * ((((x * y) % modulus) * z) % modulus)) % modulus) % (modulus-1)) < ((((((3 * A) % modulus) * D) % modulus) * ((27 * ((((x * y) % modulus) * z) % modulus)) % modulus)) % modulus)))) % modulus)) % modulus) + (flag (((((((((D * D) % modulus) * D) % modulus) * D) % modulus) + ((((((3 * A) % modulus) * D) % modulus) * ((27 * ((((x * y) % modulus) * z) % modulus)) % modulus)) % modulus)) % modulus) < ((((((D * D) % modulus) * D) % modulus) * D) % modulus)))) % modulus))) &&& (flag (((((((((3 * A) % modulus) * ((((x + y) % modulus) + z) % modulus)) % modulus) + D) % modulus) * ((27 * ((((x * y) % modulus) * z) % modulus)) % modulus)) % modulus) < ((((((((D * D) % modulus) * D) % modulus) * D) % modulus) + ((((((3 * A) % modulus) * D) % modulus) * ((27 * ((((x * y) % modulus) * z) % modulus)) % modulus)) % modulus)) % modulus))))) = 0)) ≠ 0 ↔ D^4 + 3*A*D*(27*(x*y*z)) ≤ (3*A*(x+y+z)+D)*(27*(x*y*z)) := by core_arith

-- the upper two of three words of a product, and a carry that cannot happen
example (y R : Nat) (_ : y < modulus) :
    flag (y*R/modulus % modulus < y*(R/modulus) % modulus) + y*(R/modulus)/modulus = y*R/modulus/modulus := by core_arith
example (y R : Nat) (_ : y*(R/modulus) < modulus) (_ : y*R/modulus < modulus) :
    flag (y*R/modulus < y*(R/modulus)) = 0 := by core_arith
-- the low part of a power is expanded and its high part is a product
example (a d q v : Nat) (_ : q*((3*a + (1+2*d+d*d) % modulus)/modulus + (1+d)*(1+d)/modulus) ≤ v) :
    q*((3*a + (1+d)*(1+d))/modulus) ≤ v := by core_arith
example (a d q v : Nat)
    (_ : q*((3*a + (1+3*d+3*(d*d)+d*(d*d)) % modulus)/modulus + (1+d)*((1+d)*(1+d))/modulus) ≤ v) :
    q*((3*a + (1+d)^3)/modulus) ≤ v := by core_arith
-- a room below a limit, computed as a literal less a number
example (d n p : Nat) (_ : d ≤ 3000) (_ : n*p ≤ (modulus + 3000 - d) % modulus * p) :
    n*p + d*p ≤ 3000*p := by core_arith

-- a product in two words whose factor is 1, so that the code has no product
example (x p lo mm hi : Nat) (_ : lo = x % modulus % modulus) (_ : mm = x % modulus % (modulus-1))
    (_ : hi = ((mm + modulus - lo) % modulus + modulus - if mm < lo then 1 else 0) % modulus) :
    p*(hi+lo) = p*(x%modulus) := by core_arith

/-! A solver's result in a description with other cases than the specification. -/

open Math in
example (j a b c r y : Nat) (_ : j ≤ 2) (_ : ¬j = 1) (_ : r ≤ 2^40) (_ : a ≤ 2^40) (_ : c ≤ 2^90)
    (_ : Top ({ p := [0,(if j = 0 then a else b)+1], c := c } : Convex).Below y)
    (_ : ((if j = 0 then a else b)+1)*y ≤ c) :
    IsMin (fun n => ¬ (if ¬0 = j then if ¬1 = j then if ¬2 = j then a*n+n ≤ c else b*n+n ≤ c
      else r*n ≤ c else a*n+n ≤ c)) (y+1) := by core_arith

/-! Division of a double word, one equation for each operation of the code. -/

example (h l d r_1 r_2 r_3 r_4 r_5 r_6 r_7 r_8 r_9 r : Nat) (h0 : l < modulus) (h1 : d < modulus) (h2 : h < d) (h3 : r_1 = if d = 0 then 0 else 115792089237316195423570985008687907853269984665640564039457584007913129639935 % d) (h4 : r_2 = if d = 0 then 0 else (r_1 + 1) % modulus % d) (h5 : r_3 = if d = 0 then 0 else h * r_2 % d) (h6 : r_4 = if d = 0 then 0 else l % d) (h7 : r_5 = (d + modulus - r_3) % modulus) (h8 : r_6 = (r_3 + r_4) % modulus) (h9 : r_7 = flag (r_4 < r_5)) (h10 : r_8 = flag (r_7 = 0)) (h11 : r_9 = (d * r_8) % modulus) (h12 : r = (r_6 + modulus - r_9) % modulus) :
  r = (modulus*h + l) % d := by core_arith

example (h l d r_1 r_2 r_3 r_4 r_5 r_6 r_7 r_8 r_9 r q_1 q_2 q_3 q_4 q_5 q_6 q_7 q_8 q_9 q_10 q_11 q_12 q_13 q_14 q_15 q_16 q_17 q_18 q_19 q_20 q_21 q_22 q_23 q_24 q_25 q_26 q_27 q_28 q_29 q_30 q_31 q_32 q : Nat) (h0 : l < modulus) (h1 : d < modulus) (h2 : h < d) (h3 : r_1 = if d = 0 then 0 else 115792089237316195423570985008687907853269984665640564039457584007913129639935 % d) (h4 : r_2 = if d = 0 then 0 else (r_1 + 1) % modulus % d) (h5 : r_3 = if d = 0 then 0 else h * r_2 % d) (h6 : r_4 = if d = 0 then 0 else l % d) (h7 : r_5 = (d + modulus - r_3) % modulus) (h8 : r_6 = (r_3 + r_4) % modulus) (h9 : r_7 = flag (r_4 < r_5)) (h10 : r_8 = flag (r_7 = 0)) (h11 : r_9 = (d * r_8) % modulus) (h12 : r = (r_6 + modulus - r_9) % modulus) (h13 : q_1 = flag (r > l)) (h14 : q_2 = (h + modulus - q_1) % modulus) (h15 : q_3 = (l + modulus - r) % modulus) (h16 : q_4 = (0 + modulus - d) % modulus) (h17 : q_5 = d &&& q_4) (h18 : q_6 = d / q_5) (h19 : q_7 = q_3 / q_5) (h20 : q_8 = (0 + modulus - q_5) % modulus) (h21 : q_9 = q_8 / q_5) (h22 : q_10 = (q_9 + 1) % modulus) (h23 : q_11 = (q_2 * q_10) % modulus) (h24 : q_12 = q_7 ||| q_11) (h25 : q_13 = (q_6 * 3) % modulus) (h26 : q_14 = q_13 ^^^ 2) (h27 : q_15 = (q_6 * q_14) % modulus) (h28 : q_16 = (2 + modulus - q_15) % modulus) (h29 : q_17 = (q_14 * q_16) % modulus) (h30 : q_18 = (q_6 * q_17) % modulus) (h31 : q_19 = (2 + modulus - q_18) % modulus) (h32 : q_20 = (q_17 * q_19) % modulus) (h33 : q_21 = (q_6 * q_20) % modulus) (h34 : q_22 = (2 + modulus - q_21) % modulus) (h35 : q_23 = (q_20 * q_22) % modulus) (h36 : q_24 = (q_6 * q_23) % modulus) (h37 : q_25 = (2 + modulus - q_24) % modulus) (h38 : q_26 = (q_23 * q_25) % modulus) (h39 : q_27 = (q_6 * q_26) % modulus) (h40 : q_28 = (2 + modulus - q_27) % modulus) (h41 : q_29 = (q_26 * q_28) % modulus) (h42 : q_30 = (q_6 * q_29) % modulus) (h43 : q_31 = (2 + modulus - q_30) % modulus) (h44 : q_32 = (q_29 * q_31) % modulus) (h45 : q = (q_12 * q_32) % modulus) :
  q = (modulus*h + l) / d := by core_arith

example (a b d lo mm t f hi r q_1 q_2 q_3 q_4 q_5 q_6 q_7 q_8 q_9 q_10 q_11 q_12 q_13 q_14 q_15 q_16 q_17 q_18 q_19 q_20 q_21 q_22 q_23 q_24 q_25 q_26 q_27 q_28 q_29 q_30 q_31 q_32 q : Nat) (h0 : a < modulus) (h1 : b < d) (h2 : d < modulus) (h3 : lo = (a*b) % modulus) (h4 : mm = if 115792089237316195423570985008687907853269984665640564039457584007913129639935 = 0 then 0 else a*b % 115792089237316195423570985008687907853269984665640564039457584007913129639935) (h5 : t = (mm + modulus - lo) % modulus) (h6 : f = flag (mm < lo)) (h7 : hi = (t + modulus - f) % modulus) (h8 : r = if d = 0 then 0 else a*b % d) (h9 : q_1 = flag (r > lo)) (h10 : q_2 = (hi + modulus - q_1) % modulus) (h11 : q_3 = (lo + modulus - r) % modulus) (h12 : q_4 = (0 + modulus - d) % modulus) (h13 : q_5 = d &&& q_4) (h14 : q_6 = d / q_5) (h15 : q_7 = q_3 / q_5) (h16 : q_8 = (0 + modulus - q_5) % modulus) (h17 : q_9 = q_8 / q_5) (h18 : q_10 = (q_9 + 1) % modulus) (h19 : q_11 = (q_2 * q_10) % modulus) (h20 : q_12 = q_7 ||| q_11) (h21 : q_13 = (q_6 * 3) % modulus) (h22 : q_14 = q_13 ^^^ 2) (h23 : q_15 = (q_6 * q_14) % modulus) (h24 : q_16 = (2 + modulus - q_15) % modulus) (h25 : q_17 = (q_14 * q_16) % modulus) (h26 : q_18 = (q_6 * q_17) % modulus) (h27 : q_19 = (2 + modulus - q_18) % modulus) (h28 : q_20 = (q_17 * q_19) % modulus) (h29 : q_21 = (q_6 * q_20) % modulus) (h30 : q_22 = (2 + modulus - q_21) % modulus) (h31 : q_23 = (q_20 * q_22) % modulus) (h32 : q_24 = (q_6 * q_23) % modulus) (h33 : q_25 = (2 + modulus - q_24) % modulus) (h34 : q_26 = (q_23 * q_25) % modulus) (h35 : q_27 = (q_6 * q_26) % modulus) (h36 : q_28 = (2 + modulus - q_27) % modulus) (h37 : q_29 = (q_26 * q_28) % modulus) (h38 : q_30 = (q_6 * q_29) % modulus) (h39 : q_31 = (2 + modulus - q_30) % modulus) (h40 : q_32 = (q_29 * q_31) % modulus) (h41 : q = (q_12 * q_32) % modulus) :
  q = a*b/d ∧ q ≤ a := by core_arith

example (a b d lo mm t f hi q : Nat) (h0 : a < modulus) (h1 : b < d) (h2 : d < modulus) (h3 : hi = 0) (h4 : lo = (a*b) % modulus) (h5 : mm = if 115792089237316195423570985008687907853269984665640564039457584007913129639935 = 0 then 0 else a*b % 115792089237316195423570985008687907853269984665640564039457584007913129639935) (h6 : t = (mm + modulus - lo) % modulus) (h7 : f = flag (mm < lo)) (h8 : hi = (t + modulus - f) % modulus) (h9 : q = lo / d) :
  q = a*b/d := by core_arith

/-! A difference of products, and its quotient, compared through the sign of a slope. -/

-- product of two facts
example (x m p K : Nat) (hx : x ≤ 2^208) (h : m ≤ p) : x*p + 2^208*m ≤ x*m + 2^208*p := by core_arith
example (x m c p a : Nat) (hc : 1 ≤ c) (hm : m ≤ 2^328) (hp : p ≤ 2^328) (ha : a ≤ 2^215) (hx : x ≤ 2^208)
  (h : x*m + c < 1 + (p*x + a*(x*x))) :
  1 + (p*x + a*(x*x)) - (x*m + c) < modulus*(p + 2*(a*x) - m) := by core_arith
example (x m c p a : Nat) (hc : 1 ≤ c) (hm : m ≤ 2^328) (hp : p ≤ 2^328) (ha : a ≤ 2^215) (hx : x ≤ 2^208)
  (h : x*m + c < 1 + (p*x + a*(x*x))) :
  (1 + (p*x + a*(x*x)) - (x*m + c))/modulus%modulus < p + 2*(a*x) - m := by core_arith

-- the second of two searches on one path
example (a b c v w lo hi l h : Nat) (hv : v = a*b % modulus) (hw : w = (a+c)%modulus * b % modulus)
    (hh : hi < modulus) (hl : lo < modulus) (h1 : 1 = (hi + modulus - lo) % modulus)
    (i : Math.Octave.Inv (⟨[0,0,1],0,v⟩ : Convex).Below 105 lo hi)
    (h2 : h < modulus) (l2 : l < modulus) (h3 : 1 = (h + modulus - l) % modulus)
    (j : Math.Octave.Inv (⟨[0,0,1],0,w⟩ : Convex).Below 105 l h) :
    Math.Top (⟨[0,0,1],0,w⟩ : Convex).Below (1 <<< (h-1)) ∧
      Math.Newton.left (⟨[0,0,1],0,w⟩ : Convex) 2 1 (2^64) (1 <<< (h-1)) ≤ 9 := by core_arith

-- the assets left after a rounded withdrawal still cover the units left
example (total assets units paid : Nat) (h1 : total ≤ assets) (h2 : units ≤ total) (h3 : paid ≤ assets)
    (h : paid*(total+1) ≤ units*(assets+1)) : total-units ≤ assets-paid := by core_arith
-- a step between two greatest roots keeps the invariant of an older root
example (x y dx dy t p q : Nat) (inv : t^2 ≤ x*y) (h1 : p^2 ≤ x*y) (h2 : ¬ (p+1)^2 ≤ x*y)
    (h3 : q^2 ≤ (x+dx)*(y+dy)) (le : p ≤ q) : (t+(q-p))^2 ≤ (x+dx)*(y+dy) := by core_arith
-- two rounded shares of the same whole
example (x y t u : Nat) (inv : t^2 ≤ x*y) (pos : 0 < u) (le : u ≤ t) :
    (t-u)^2 ≤ (x-x*u/t)*(y-y*u/t) := by core_arith
-- a common factor of both sides
example (x y t a : Nat) (inv : t^2 ≤ x*y) : a^2*(t*t) ≤ (x*a)*(y*a) := by core_arith

/-! Comparisons of factors that follow only from several facts together. -/

-- a payout at a price with virtual shares does not lower the price: here `v < n` is impossible
example (n v a b : Nat) (h : n*(a+1) ≤ v*(b+1)) (l : b ≤ a) : b+n ≤ a+v := by core_arith
example (n v a b c : Nat) (h : n*(a+c) ≤ v*(b+c)) (l : b ≤ a) (p : 0 < c) : b+n ≤ a+v := by core_arith
-- a parameter that moves from one value to another between two times: the elapsed part is below the whole
example (s e now start stop : Nat) (b : s < 10^6) (c : e < 10^6) (h : now < stop) (p : start ≤ now) (l : s ≤ e) :
  s + (e-s)*(now-start)/(stop-start) < 10^6 := by core_arith
example (s e now start stop : Nat) (a : 0 < e) (b : s < 10^6) (h : now < stop) (p : start ≤ now) (l : e < s) :
  0 < s - (s-e)*(now-start)/(stop-start) := by core_arith

/-! A product is not zero because one of its words is not. The first case adds that the second one does not hold. -/

example (s c : Nat) (hs : s < modulus) (t : (¬s = 0 ∧ ¬c = 0) ∧ s*c < modulus ∨ modulus ≤ s*c) : 1 ≤ s*c := by core_arith
-- three words, as the code tests them
example (s a b i w : Nat) (hs : s < modulus)
  (e : w = (((flag (¬s*(a*b+i)%modulus = 0) &&& flag (s*(a*b+i)/modulus%modulus = 0)) |||
    flag (¬s*(a*b+i)/modulus%modulus = 0)) &&& flag (s*(a*b+i)/modulus/modulus = 0)))
  (t : ¬(s*(a*b+i)/modulus/modulus = 0 ∧ w = 0)) : 1 ≤ s*(a*b+i) := by core_arith

/-! Exact division by a constant, which multiplies by the inverse of its odd part. -/

-- The quotient needs two words, and this is the lower one. The code has reduced the high word before, and the two
-- parts of the dividend are added. Nothing says whether there is a borrow.
example (N x : Nat) (h : N < 2^500)
  (e : x = 17497318505782647647959833298358359970499013432084118253827876434457503633071 *
    (3450873173395281893717377931138512726225554486085193277581262111899648*(N/modulus%31536000000000000000000000 - flag (N%modulus < N%31536000000000000000000000)) + (N - N%31536000000000000000000000)%modulus/33554432) % modulus) :
  x = N/31536000000000000000000000 % modulus := by core_arith
example (N x : Nat) (h : N < 2^500)
  (e : x = 17497318505782647647959833298358359970499013432084118253827876434457503633071 *
    (3450873173395281893717377931138512726225554486085193277581262111899648*(N/modulus - flag (N%modulus < N%31536000000000000000000000)) + (N - N%31536000000000000000000000)%modulus/33554432) % modulus) :
  x = N/31536000000000000000000000 % modulus := by core_arith

-- 1000 = 125 * 2^3. The rest of a double word is put together from those of its two words.
example (n r : Nat) (hr : r = n/modulus*936%1000 + n%modulus%1000) (one : r < 1000) (le : r ≤ n%modulus) (h : n/1000 < modulus) :
  77812283967476483324639701925838274077397429695310459034515496453317623118037 * (n/modulus*2^253%modulus ||| (n-r)%modulus/8) % modulus = n/1000 := by core_arith
-- the low word borrows from the high one
example (n r : Nat) (hr : r = n/modulus*936%1000 + n%modulus%1000 - 1000) (two : 1000 ≤ n/modulus*936%1000 + n%modulus%1000)
    (lt : n%modulus < r) (h : n/1000 < modulus) :
  77812283967476483324639701925838274077397429695310459034515496453317623118037 * ((n/modulus-1)*2^253%modulus ||| (n-r)%modulus/8) % modulus = n/1000 := by core_arith
-- an odd divisor: the high word does not occur
example (n r : Nat) (hr : r = n/modulus%3 + n%modulus%3) (one : r < 3) (h : n/3 < modulus) :
  77194726158210796949047323339125271902179989777093709359638389338608753093291 * ((n-r)%modulus) % modulus = n/3 := by core_arith
-- no remainder at all
example (x : Nat) (h : 7000*x < modulus) : 77812283967476483324639701925838274077397429695310459034515496453317623118037 * (7000*x%modulus/8) % modulus = 7*x := by core_arith

/-! A share of a number does not exceed it, whatever form the dividend has. Subtracting it from a word needs that. -/

example (s x y : Nat) (_ : y < modulus) (_ : 0 < x) :
    (y + modulus - 997*s*y/(997*s + 1000*x)) % modulus = y - 997*s*y/(997*s + 1000*x) := by core_arith
example (s x y : Nat) (_ : y < modulus) (_ : 0 < y) (_ : 0 < x) :
    0 < (y + modulus - 997*s*y/(997*s + 1000*x)) % modulus := by core_arith
example (a b y z : Nat) (_ : z < modulus) (_ : 5*y ≤ z) (_ : 0 < b) :
    (z + modulus - 15*a*y/(3*a + b)) % modulus = z - 15*a*y/(3*a + b) := by core_arith
example (n d y z : Nat) (_ : 3*n ≤ d) (_ : y*z < modulus) (_ : 0 < d) :
    (y*z + modulus - 3*n*y*z/d) % modulus = y*z - 3*n*y*z/d := by core_arith
-- Rounded up, in the three ways of the code.
example (s x y : Nat) (_ : y < modulus) (_ : 0 < x) :
    (y + modulus - (997*s*y + (997*s + 1000*x - 1))/(997*s + 1000*x)) % modulus =
      y - (997*s*y + (997*s + 1000*x - 1))/(997*s + 1000*x) := by core_arith
example (s x y : Nat) (_ : y < modulus) (_ : 0 < x) :
    (y + modulus - (997*s*y/(997*s + 1000*x) + (if 997*s*y%(997*s + 1000*x) = 0 then 0 else 1))) % modulus =
      y - (997*s*y/(997*s + 1000*x) + (if 997*s*y%(997*s + 1000*x) = 0 then 0 else 1)) := by core_arith
example (s x y : Nat) (_ : y < modulus) (_ : 0 < x) (_ : 0 < 997*s*y) :
    (y + modulus - ((997*s*y - 1)/(997*s + 1000*x) + 1)) % modulus =
      y - ((997*s*y - 1)/(997*s + 1000*x) + 1) := by core_arith
-- The quotient of two words. Its high word is 0, because the dividend is a share of a word times the divisor.
example (s a b : Nat) (_ : b < modulus) (_ : ¬s = 0) :
    (modulus*(997*(s*b)/modulus - (1000*a + s*997)*(997*(s*b)/(modulus*997*s + modulus*1000*a))) +
      997*(s*b)%modulus)/(997*s + 1000*a) = 997*(s*b)/(997*s + 1000*a) := by core_arith
-- The same as a fact, with a borrow that was 0.
example (s a b l w v : Nat) (_ : b < modulus) (_ : w < modulus) (_ : 997*s + 1000*a < modulus) (_ : ¬s = 0)
    (_ : w = (modulus*((modulus + 997*(s*b)/modulus)%modulus) + 997*(s*b)%modulus)/(997*s + 1000*a))
    (_ : ¬(¬w < l ∧ w ≤ b)) (_ : v = 997*(s*b)/(997*s + 1000*a)) (_ : ¬v < l) : False := by core_arith
-- Quotients by one divisor compare like the dividends.
example (n d : Nat) (_ : 0 < n) (_ : n%modulus = 0) :
    ((modulus - 1 + n)%modulus + modulus*(n/modulus - 1))/d + 1 = 1 + (n - 1)/d := by core_arith
example (a b d : Nat) (_ : a ≤ b) : a/d ≤ b/d + 1 := by core_arith

/-! False conditions. -/

/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (s x y : Nat) (_ : y < modulus) (_ : 0 < x) :
    (y + modulus - 1000*s*y/(997*s + x)) % modulus = y - 1000*s*y/(997*s + x) := by core_arith

/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (a b y z : Nat) (_ : z < modulus) (_ : 4*y ≤ z) (_ : 0 < b) :
    (z + modulus - 15*a*y/(3*a + b)) % modulus = z - 15*a*y/(3*a + b) := by core_arith

/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (s x y : Nat) (_ : y < modulus) (_ : 0 < x) :
    (y + modulus - (997*s*y/(997*s + 1000*x) + 1)) % modulus = y - (997*s*y/(997*s + 1000*x) + 1) := by core_arith

/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (n y d : Nat) (_ : n ≤ d + 1) (_ : 0 < d) : n*y/d + (if n*y%d = 0 then 0 else 1) ≤ y := by core_arith

/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (n d : Nat) (_ : 0 < n) (_ : n%modulus = 0) :
    ((modulus - 1 + n)%modulus + modulus*(n/modulus))/d = (n - 1)/d := by core_arith

/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (a b d : Nat) (_ : a ≤ b + 1) : a/d ≤ b/d := by core_arith

-- the assets can exceed the shares by one
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (n v a b : Nat) (h : n*(a+1) ≤ v*(b+1)) (l : b ≤ a+1) : b+n ≤ a+v := by core_arith
-- the time may be after the end
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (s e now start stop : Nat) (a : 0 < s) (b : s < 10^6) (c : e < 10^6) (p : start ≤ now) (l : s ≤ e) :
  s + (e-s)*(now-start)/(stop-start) < 10^6 := by core_arith
-- exact division: a wrong unit of the high word
/-- error: core_arith: no proof -/
#guard_msgs (error, substring := true) in
example (n r : Nat) (hr : r = n/modulus*937%1000 + n%modulus%1000) (one : r < 1000) (le : r ≤ n%modulus) (h : n/1000 < modulus) :
  77812283967476483324639701925838274077397429695310459034515496453317623118037 * (n/modulus*2^253%modulus ||| (n-r)%modulus/8) % modulus = n/1000 := by core_arith
-- exact division: the inverse of 127
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (n r : Nat) (hr : r = n/modulus*936%1000 + n%modulus%1000) (one : r < 1000) (le : r ≤ n%modulus) (h : n/1000 < modulus) :
  108498099364099427207912970204991031768024631300875804099964192889304428560255 * (n/modulus*2^253%modulus ||| (n-r)%modulus/8) % modulus = n/1000 := by core_arith
-- exact division: the remainder is not taken away
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (n : Nat) (h : n/3 < modulus) : 77194726158210796949047323339125271902179989777093709359638389338608753093291 * (n%modulus) % modulus = n/3 := by core_arith
-- missing check
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (q a : Nat) (hq : q < modulus) (ha : a < modulus) : (q + modulus - a) % modulus = q - a := by core_arith
-- a choice without a jump is not always its first arm
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (c b p w : Nat) (hb : b ≤ 10^30) (hp : p ≤ 10^30) (hw : w = (flag (c = 0) * (b ^^^ p)) ^^^ p) :
  w = b := by core_arith
-- a carry between the lower words is possible
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (a b : Nat) : (a+b)/modulus ≤ a/modulus + b/modulus := by core_arith
-- the low part of another number
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (a b d q v : Nat) (_ : q*((3*a + (b+d*b) % modulus)/modulus + b*(1+d)/modulus) ≤ v) :
  q*((4*a + (1+d)*b)/modulus) ≤ v := by core_arith
-- a test of the low word says nothing about the whole number
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (x lo mm hi : Nat) (_ : lo = x % modulus % modulus) (_ : mm = x % modulus % (modulus-1))
    (_ : hi = ((mm + modulus - lo) % modulus + modulus - if mm < lo then 1 else 0) % modulus)
    (_ : ¬(10^30 < lo ∧ hi = 0)) : x ≤ 10^30 := by core_arith
-- no limit on the number subtracted
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (d n x : Nat) (_ : n ≤ (modulus + 3000 - d) % modulus) (_ : x ≤ d) : x + n ≤ 3000 := by core_arith
-- 512 bits are not enough
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (D x : Nat) (h : D < modulus) : D^3 < modulus*modulus := by core_arith
-- rounding in the wrong direction
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (A S d : Nat) (hA : 0 < A) (hS : 0 < S) (h1 : A < 2^112) (h2 : S < 2^112) (h3 : d < 2^112) :
  IsMin (fun m => d*S ≤ m*A) (d*S/A) := by core_arith
-- off by one
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (x y s b : Nat) (hx : 0 < x) (hy : 0 < y) (hs : 0 < s) (h : IsMax (fun b => b * (1000*x + 997*s) ≤ 997 * s * y) b) :
  b + 1 < y := by core_arith
-- a least and a greatest number leave the numbers in their conditions hardly any choice
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (x y s x' y' s' dx m : Nat) (_ : dx * s ≤ x * m) (_ : ¬ x = 0) (_ : ¬ y = 0) (_ : ¬ s = 0) (_ : x < 2^60) (_ : s < 2^60) (_ : y < 2^60)
    (_ : ¬ x' = 0) (_ : ¬ y' = 0) (_ : ¬ s' = 0) (_ : x' < 2^60) (_ : s' < 2^60) (_ : x * y * s' ^ 2 ≤ x' * y' * s ^ 2)
    (_ : ¬ y' - 1 = 0 → x' * (y' - 1) * s ^ 2 < x * y * s' ^ 2) (_ : s' = s + m) (_ : x' = x + dx) : y' < 2^60 := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (a b c d n : Nat) (_ : 0 < a) (_ : 0 < b) (_ : c < 2^60) (_ : d < 2^60) (_ : a*b*n ≤ c*d^2) (_ : c*d^2 < a*b*(n+1)) :
  n ≤ 2^100 := by core_arith
-- fee over the limit
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (g f : Nat) (hf : f ≤ 10^11) (hg : g ≤ 10^30) : (g + modulus - g*f%modulus/10^10)%modulus = g - g*f/10^10 := by core_arith
-- a product with a bounded sum, one below its largest value
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (l r : Nat) (h : l+r ≤ 100) : r*l ≤ 2499 := by core_arith

-- a search that starts before its argument is bounded, on a path with a selector and an earlier search
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (sel x y dx dy v w lo hi : Nat) (hs : sel < modulus) (h0 : 1997931255 = sel >>> 224)
    (hx : x ≤ 10^30) (hy : y ≤ 10^30) (h1 : dx < modulus) (h2 : dy < modulus) (h3 : x ≤ (dx + x) % modulus)
    (h4 : ¬ 10^30 < (dx + x) % modulus) (hv : v = y*x % modulus) (hh : hi < modulus) (hl : lo < modulus)
    (h5 : 1 = (hi + modulus - lo) % modulus) (i : Math.Octave.Inv (⟨[0,0,1],0,v⟩ : Convex).Below 105 lo hi)
    (hw : w = (dy + y) % modulus * ((dx + x) % modulus) % modulus) :
    Math.Octave.Inv (⟨[0,0,1],0,w⟩ : Convex).Below 105 0 105 := by core_arith

-- the older root may be stale: without `p` as the greatest root the step is too large
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (x y dx dy t p q : Nat) (inv : t^2 ≤ x*y) (h1 : p^2 ≤ x*y)
    (h3 : q^2 ≤ (x+dx)*(y+dy)) (le : p ≤ q) : (t+(q-p))^2 ≤ (x+dx)*(y+dy) := by core_arith
-- the rests of rounded shares are not below the exact rest
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (x y t u : Nat) (inv : t^2 ≤ x*y) (pos : 0 < u) (le : u ≤ t) :
    (x-x*u/t)*(y-y*u/t) ≤ (t-u)^2 := by core_arith

/-! Conditions that the arguments of a method have to satisfy, and long words. -/

-- the clauses of a condition are nested choices, and each gives a bound
example (A B C x : Nat) (h : (if A = 0 then 0 else if 10 < B then 0 else if C ≤ 10^6 then 1 else 0) = 1)
    (hx : x = C*3 % modulus) : 0 < A ∧ B ≤ 10 ∧ x = 3*C := by core_arith
example (A B : Nat) (h : (if 10 < A then 1 else if B < 7 then 1 else 0) = 0) : A ≤ 10 ∧ 7 ≤ B := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (A : Nat) : (if 10 < A then 0 else 1) = 1 := by core_arith

-- two-word comparisons in any order and negated
example (u v : Nat) (h : ¬(v/modulus ≤ u/modulus ∧ ¬(u%modulus < v%modulus ∧ u/modulus = v/modulus))) :
    u < v := by core_arith
example (u v : Nat) (h : ¬(u/modulus = v/modulus ∧ u%modulus < v%modulus) ∧ v/modulus ≤ u/modulus) :
    v ≤ u := by core_arith

-- the high word of a product, when the low word groups its factors in another way
example (A x y z k lo mm : Nat) (hk : k < modulus) (hl : lo = k*A % modulus * (x+(y+z)) % modulus)
    (hm : mm = A*(x+(y+z)) % modulus * k % (modulus-1)) :
    ((mm + modulus - lo) % modulus + modulus - (if mm < lo then 1 else 0)) % modulus =
      A*(x+(y+z)) % modulus * k / modulus := by core_arith

-- what is known, with the factors in other groups
example (a b c d e : Nat) (h : a*(b*c+d) + a*e ≤ d*(a+b*e)) : a*(d+(e+c*b)) ≤ a*d + d*b*e := by core_arith

-- a word that wraps next to a literal of another size: the linear solver would not end
example (x y z A p q u v : Nat) (hA : A < modulus) (r : (if A = 0 then 0 else if A ≤ 10^6 then 1 else 0) = 1)
    (rx : x ≤ 10^30) (ry : y*10^12 ≤ 10^30) (rz : z*10^12 ≤ 10^30) (hp : p = x*y % modulus)
    (hq : q = z*p % modulus) (hu : u = A*3 % modulus)
    (hv : v = (u + (modulus-1)) % modulus * q % modulus) : v = (3*A-1)*(x*(y*z)) := by core_arith

/-! A proof may get other terms in place of its numbers later, for example words of the calldata.
The kernel must not start to compute with them. -/

/-- A proposition without numbers, here `P`, must not turn sums into definitions. -/
example (P : Nat → Nat → (Nat → Nat) → Prop) (s t : Nat → Nat) (o f a u v w : Nat) (_ : f < 2^256) (_ : a < 2^256)
    (_ : u = s 0) (_ : u < 2^256) (_ : a ≤ u) (_ : f ≤ (u + 2^256 - a) % 2^256) (_ : v = s 1) (_ : v < 2^256)
    (_ : w = s 2) (_ : w < 2^256) (_ : s 0 + s 1 + s 2 = 10000) (_ : ¬ 2^256 ≤ f) (_ : ¬ s 0 < a) (_ : a ≤ s 0)
    (_ : ¬ s 0 - a < f) (_ : P o (a+f) t) (_ : t 1 = s 1 + a) (_ : t 0 = s 0 - (a+f))
    (_ : s 0 - (a+f) + (s 1 + a) + t 2 = 10000) : t 2 = (w + f) % 2^256 := by core_arith

/-! Loops for powers, their exits, and a search whose test has the unknown in the exponent. -/
open Math in
example (n : Nat) (_ : n ≤ 300) : Power.Capped 10 n (2^256-1) 1 10 n ∧ clog (n+1) ≤ 10 := by core_arith
open Math in
example (n x l : Nat) (_ : n < 78) (_ : l < 2^256) (_ : Power.Inv 10 n x l) (_ : ¬ l = 0) :
    Power.Inv 10 n (x*10 % 2^256) ((l + 2^256 - 1)%2^256) ∧ (l + 2^256 - 1)%2^256 < l := by core_arith
-- Equations that lead back to the variable they start from.
open Math in
example (n x l m : Nat) (_ : n < 78) (_ : l < 2^256) (_ : Power.Inv 10 n x l) (_ : ¬ l = 0) (_ : l = m) (_ : m = l) :
    Power.Inv 10 n (x*10 % 2^256) ((l + 2^256 - 1)%2^256) ∧ (l + 2^256 - 1)%2^256 < l := by core_arith
open Math in
example (n x l m k : Nat) (_ : n < 78) (_ : l < 2^256) (_ : Power.Inv 10 n x l) (_ : ¬ l = 0) (_ : l = m) (_ : m = k)
    (_ : k = l) : Power.Inv 10 n (x*10 % 2^256) ((l + 2^256 - 1)%2^256) ∧ (l + 2^256 - 1)%2^256 < l := by core_arith
open Math in
example (a n x x' y y' l : Nat) (_ : x < 2^256) (_ : ¬ x' = 0)
    (_ : Power.Capped a n (2^256-1) (x+2^256*x') (y+2^256*y') l) (_ : l = 0) (_ : a^n < 2^256) : False := by core_arith
open Math in
example (n w h : Nat) (_ : n < 2^256) (_ : h - w = 1)
    (_ : Halving.Inv (fun z => z ≤ 255 ∧ 2^z ≤ n ∨ 255 < z ∧ False) 256 w h) :
    IsMax (fun z => z ≤ 255 ∧ 2^z ≤ n) w := by core_arith

open Lean Meta Elab Command in
/-- The kernel checks a proof again with terms in place of its numbers that it could unroll. -/
elab "recheck" n:ident : command => liftTermElabM do
  let c ← getConstInfo (← realizeGlobalConstNoOverload n)
  let some v := c.value? (allowOpaque := true) | throwError "no proof"
  withLocalDeclD `data (mkApp (mkConst ``List [0]) (mkConst ``Nat)) fun data => do
    let mut (v,t,i) := (v,c.type,0)
    while t.isForall && t.bindingDomain!.isConstOf ``Nat do
      let x ← mkAppM ``HAdd.hAdd #[← mkAppM ``List.getD #[data,mkNatLit i,mkNatLit 0],mkNatLit (2^256-1)]
      let x ← mkAppM ``HDiv.hDiv #[← mkAppM ``HMod.hMod #[x,mkNatLit (2^256)],mkNatLit 4]
      (v,t,i) := (v.beta #[x],t.bindingBody!.instantiate1 x,i+1)
    let d := .thmDecl {name := `heavy, levelParams := [], type := ← mkForallFVars #[data] t, value := ← mkLambdaFVars #[data] v}
    if let .error e := (← getEnv).addDeclCore 0 0 d none then throwError "{e.toMessageData (← getOptions)}"

theorem heavy_xor (x y : Nat) (h : y < 2^250) :
    (((x+(2^256-1))%2^256/4 ^^^ y) + (y ||| (x+(2^256-1))%2^256/4))/2 < 2^256 := by core_arith
-- a word below 2^238 and one shifted by 238 bits, whose top is cut off, have no bit in common
example (x y : Nat) (h : x < 2^256) : (2^238*(y+1) % 2^256 ||| x/2^18) = 2^238*(y+1) % 2^256 + x/2^18 := by core_arith
example (x y : Nat) (h : x < 2^256) : (x/2^18 ||| (y+1)*2^238 % 2^256) = x/2^18 + (y+1)*2^238 % 2^256 := by core_arith
theorem heavy_octave (x y v : Nat)
    (i : Math.Octave.Inv (⟨[0,0,1],0,(x+(2^256-1))%2^256/4⟩ : Convex).Below 105 v ((y+(2^256-1))%2^256/4)) :
    v < (y+(2^256-1))%2^256/4 := by core_arith
theorem heavy_share (x y t u : Nat) (inv : t^2 ≤ x*y) (pos : 0 < u) (le : u ≤ t) :
    (t-u)^2 ≤ (x-x*u/t)*(y-y*u/t) := by core_arith
theorem heavy_root (x y dx dy t p q : Nat) (inv : t^2 ≤ x*y) (h1 : p^2 ≤ x*y) (h2 : ¬ (p+1)^2 ≤ x*y)
    (h3 : q^2 ≤ (x+dx)*(y+dy)) (le : p ≤ q) : (t+(q-p))^2 ≤ (x+dx)*(y+dy) := by core_arith
recheck heavy_xor
recheck heavy_octave
recheck heavy_share
recheck heavy_root

/-! A payout and its charge, in the words of the code and as a choice. -/

-- a factor that is a word difference: its own reduction is dropped under the outer one
example (f x y : Nat) (hf : f ≤ 10^10) (hx : x ≤ 10^30) (h : y < x) :
    f * ((x + modulus - y) % modulus) % modulus / 10^10 = f * (x - y) / 10^10 := by core_arith
example (f x y : Nat) (hf : f ≤ 10^10) (hx : x ≤ 10^30) (hy : y < modulus) :
    f * (flag (y < x) * ((x + modulus - y) % modulus)) % modulus = f * (if x ≤ y then 0 else x - y) := by core_arith
-- `y` can be the larger one
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (f x y : Nat) (hf : f ≤ 10^10) (hx : x ≤ 10^30) (hy : y < modulus) :
    f * ((x + modulus - y) % modulus) % modulus = f * (x - y) := by core_arith
-- the product can wrap
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (f x y : Nat) (hf : f < modulus) (hx : x ≤ 10^30) (h : y < x) :
    f * ((x + modulus - y) % modulus) % modulus = f * (x - y) := by core_arith

-- Which entry is paid out decides everything else. A condition that the facts settle uses up no case.
example (j r0 r1 r2 y f min g c p : Nat) (hj : j ≤ 2) (h2 : ¬j = 2) (hy : y ≤ 2^208) (hf : f ≤ 10^10)
    (a0 : r0 ≤ 10^30) (a1 : r1*10^12 ≤ 10^30) (a2 : r2*10^12 ≤ 10^30)
    (h : min ≤ (flag (1+y < if j = 0 then r0 else if j = 1 then r1*10^12 else r2*10^12) *
        (((if j = 0 then r0 else if j = 1 then r1*10^12 else r2*10^12) + modulus - (1+y)) % modulus) + modulus -
      f * (flag (1+y < if j = 0 then r0 else if j = 1 then r1*10^12 else r2*10^12) *
        ((if j = 0 then r0 else if j = 1 then r1*10^12 else r2*10^12) + modulus - (1+y))) % modulus / 10^10) % modulus /
      (10^12 ^^^ flag (j = 0) * (10^12+1)))
    (hg : g = if (if ¬j = 0 then if y+1 < r1*10^12 then 1 else 0 else if y+1 < r0 then 1 else 0) = 0 then 0
      else if ¬j = 0 then r1*10^12 - (y+1) else r0 - (y+1))
    (hc : c = g*f/10^10) (hp : p = (g-c) / if ¬j = 0 then 10^12 else 1) : ¬p < min := by core_arith

open Lean Elab Tactic in
/-- Whether the search has values that satisfy the facts, and can drop comparisons that are false for them. -/
elab "has_models" : tactic => withMainContext do
  let facts ← (← getLCtx).foldlM (init := #[]) fun out d => do
    if !d.isImplementationDetail && (← Meta.isProp d.type) then return out.push d.type else return out
  if ((← Refute.setup facts (mkConst ``False)).models 1 20).isEmpty then throwError "no model"

-- A fact that mentions no number changes none.
example (readOnly : Bool) (free : readOnly = false) (x y : Nat) (h : x < y) : True := by has_models; trivial
-- One that does, and that cannot be evaluated, may exclude the values.
/-- error: no model -/
#guard_msgs in
example (f : Nat → Bool) (x y : Nat) (free : f x = false) (h : x < y) : True := by has_models; trivial

open Lean Elab Tactic in
/-- Whether the search finds values that satisfy the facts and not this claim. -/
elab "refuted " claim:term : tactic => withMainContext do
  let facts ← (← getLCtx).foldlM (init := #[]) fun out d => do
    if !d.isImplementationDetail && (← Meta.isProp d.type) then return out.push d.type else return out
  let claim ← instantiateMVars (← elabTerm claim (some (.sort 0)))
  let run : M Bool := do
    sampled facts (← Refute.setup facts (mkConst ``False))
    falsified claim
  unless ← run.run' {} do throwError "no values against it"

-- A product in two words, and a test says that the upper one is zero. The lower one still follows from the product,
-- and the values can grow. Otherwise the search for a proof has to find out that the claim is false.
example (x y low high : Nat) (_ : high = 0)
    (_ : low < 115792089237316195423570985008687907853269984665640564039457584007913129639936)
    (_ : low + high * 115792089237316195423570985008687907853269984665640564039457584007913129639936 = x * y)
    (_ : 1000 < x) (_ : x ≤ y) (_ : y ≤ 1000000000000000000000000000000) : True := by
  refuted x * y < 10000000000000000000000000000000000000000
  trivial

open Lean Elab Tactic in
/-- How many values of an earlier goal satisfy the facts of this one. The first goal finds its own. -/
elab "recalled" n:num : tactic => withMainContext do
  let setup : TacticM Refute.Problem := do
    let facts ← (← getLCtx).foldlM (init := #[]) fun out d => do
      if !d.isImplementationDetail && (← Meta.isProp d.type) then return out.push d.type else return out
    Refute.setup facts (mkConst ``False)
  let p ← setup
  let found := (p.recall (← (← Undecided.store).get).samples).size
  unless found = n.getNat || n.getNat = 1 && 0 < found do throwError "{found} values"
  discard <| Refute.samples p

-- Values of one goal serve the next one, with a new number, but only if they satisfy its own facts.
example (x y : Nat) (h : x < y) (g : y < 2^20) : True ∧ (y < x → True) := by
  recalled 0
  constructor
  · have ⟨z,hz⟩ : ∃ z, z = x+y := ⟨_,rfl⟩
    recalled 1; trivial
  · intro other
    recalled 0; trivial

open Lean Elab Tactic in
/-- The range of a number that a law takes instead of a choice comes from values that the path knows. Chance finds none
for these facts. -/
elab "known_range" x:term:max y:term:max : tactic => withMainContext do
  let facts ← (← getLCtx).foldlM (init := #[]) fun out d => do
    if !d.isImplementationDetail && (← Meta.isProp d.type) then return out.push (d.type,d.toExpr) else return out
  let (x,y) := (← elabTerm x none,← elabTerm y none)
  Undecided.enter
  if let .ok (low,top) ← Summary.range facts y then throwError "chance finds values from {low} to {top}"
  (← Undecided.store).modify fun s => {s with samples := #[(({} : Hence.Core.Tactic.ExprMap Nat).insert x 5152704713).insert y (5152704713+5)]}
  let .ok (low,top) ← Summary.range facts y | throwError "the known values are not used"
  unless low ≤ 5152704713+5 && 5152704713+5 ≤ top do throwError "from {low} to {top}"

example (x y : Nat) (_ : y = x+5) (_ : x < 2^40) (_ : x % 1009 = 17) (_ : x % 2003 = 1234) (_ : x % 3001 = 2718) : True := by
  known_range x y
  trivial

-- A difference with nothing subtracted leaves a full word more, also under an operation on bits.
example (x y z w : Nat) (hz : z < 8) (h : w = z*(x*(modulus+y)%modulus ||| y/8)%modulus) :
    w = z*(x*y%modulus ||| y/8)%modulus := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (x y z w : Nat) (hz : z < 8) (h : w = z*(x*(modulus+1+y)%modulus ||| y/8)%modulus) :
    w = z*(x*y%modulus ||| y/8)%modulus := by core_arith

/-! Products of long numbers, added up by hand. -/

-- A sum by hand: a carry leaves the high word of a product, and the low one without the reductions of its factors.
example (x y t : Nat) : t*(x%modulus*(y/modulus)/modulus + (x%modulus*(y%modulus)/modulus + x*(y/modulus)%modulus)/modulus) = t*(x%modulus*y/(modulus*modulus)) := by core_arith
example (x y t : Nat) : t*((x%modulus*(y%modulus)/modulus + x*(y/modulus))%modulus) = t*(x%modulus*y/modulus%modulus) := by core_arith
-- The third word of a product of two products.
example (a b c d t : Nat) (_ : a < modulus) (_ : b < modulus) (_ : c < modulus) (_ : d < modulus) :
    t*(c*d/modulus*(a*b%modulus)/modulus + ((a*b%modulus*(c*d%modulus)/modulus + a*(b*(c*d/modulus))%modulus)/modulus + (c*(d*(a*b/modulus)) + (a*(b*(c*d/modulus)) + a*b%modulus*(c*d%modulus)/modulus)%modulus)/modulus)) =
      t*(a*b*(c*d)/(modulus*modulus)) := by core_arith
-- The words of a square.
example (x t : Nat) : t*((2*(x*(x/modulus)) + (x%modulus)*(x%modulus)/modulus)%modulus) = t*(x*x/modulus%modulus) := by core_arith
example (x t : Nat) : t*((x/modulus)*(x/modulus) + (2*((x/modulus)*(x%modulus)) + (x%modulus)*(x%modulus)/modulus)/modulus) = t*(x*x/(modulus*modulus)) := by core_arith
-- A number of three words by one of two.
example (x y t : Nat) : t*((y/modulus%modulus*(x%modulus) + y%modulus*(x/modulus) + y%modulus*(x%modulus)/modulus)%modulus) =
    t*(x*y/modulus%modulus) := by core_arith
example (x y t : Nat) : t*(((y/(modulus*modulus))*(x%modulus) + y/modulus%modulus*(x/modulus) +
      (y/modulus%modulus*(x%modulus) + y%modulus*(x/modulus) + y%modulus*(x%modulus)/modulus)/modulus)%modulus) =
    t*(x*y/(modulus*modulus)%modulus) := by core_arith
example (x y t : Nat) : t*((y/(modulus*modulus))*(x/modulus) + ((y/(modulus*modulus))*(x%modulus) + y/modulus%modulus*(x/modulus) +
      (y/modulus%modulus*(x%modulus) + y%modulus*(x/modulus) + y%modulus*(x%modulus)/modulus)/modulus)/modulus) =
    t*(x*y/(modulus*modulus*modulus)) := by core_arith
-- The low word of one sum stands as the word of a product in the other one.
example (x y t : Nat) : t*((y*(x/modulus) + (x%modulus)*(y%modulus)/modulus)/modulus +
      ((x%modulus)*(y/modulus) + x*(y%modulus)/modulus%modulus)/modulus) = t*(x*y/(modulus*modulus)) := by core_arith
-- The high word of a sum stands as one quotient.
example (a b c x t : Nat) (_ : x < modulus) : t*((c + (a/modulus + b/modulus)%modulus)/modulus + (b + modulus*(a/modulus))/(modulus*modulus)) =
    t*((c + a/modulus + b/modulus)/modulus) := by core_arith

/-! The three words of one number that is a choice, as two branches of the code leave them. -/

example (a b c p q r s t z : Nat) (ha : a < modulus) (hb : b < modulus) (hc : c < modulus)
    (h : a + b*115792089237316195423570985008687907853269984665640564039457584007913129639936 +
      c*13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096 =
        if z = 0 then p else p + q*r/s) :
    t*a = t*((if z = 0 then p else p + q*r/s) % modulus) := by core_arith
example (a b c p q r s t z : Nat) (ha : a < modulus) (hb : b < modulus) (hc : c < modulus)
    (h : a + b*115792089237316195423570985008687907853269984665640564039457584007913129639936 +
      c*13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096 =
        if z = 0 then p else p + q*r/s) :
    t*b = t*((if z = 0 then p else p + q*r/s) / modulus % modulus) := by core_arith

/-! The normal form of a path, before the specification has said everything. -/

open Lean Elab Tactic in
/-- The facts as the goals of a path get them. -/
elab "condensed" : tactic => do
  match ← condense (← getMainGoal) fun _ => false with
  | some g => replaceMainGoal [g]
  | none => replaceMainGoal []

-- The payout of a pool, a product of two words by one. Only the goal says that the quotient is a word, and until
-- then the code of the division has to stay as it is.
example (T u w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 A w19 w20 w22 w23 w24 w26 w27 w28 w29 w30 :
    Nat) (h0 : T < modulus) (h1 : u < modulus) (h2 : w2 = T) (h3 : w2 < modulus) (h4 : w3 < modulus) (h5 : w3 = (w2 +
    1) % modulus / ((w2 + 1) % modulus &&& (modulus - (w2 + 1) % modulus) % modulus)) (h6 : w4 < modulus) (h7 : w4 =
    w3 * 3 % modulus) (h8 : w5 < modulus) (h9 : w5 = w3 * (2 ^^^ w4) % modulus) (h10 : w6 < modulus) (h11 : w6 =
    (115792089237316195423570985008687907853269984665640564039457584007913129639938 - w5) % modulus * (2 ^^^ w4) %
    modulus) (h12 : w7 < modulus) (h13 : w7 = w3 * w6 % modulus) (h14 : w8 < modulus) (h15 : w8 =
    (115792089237316195423570985008687907853269984665640564039457584007913129639938 - w7) % modulus * w6 % modulus)
    (h16 : w9 < modulus) (h17 : w9 = w3 * w8 % modulus) (h18 : w10 < modulus) (h19 : w10 =
    (115792089237316195423570985008687907853269984665640564039457584007913129639938 - w9) % modulus * w8 % modulus)
    (h20 : w11 < modulus) (h21 : w11 = w3 * w10 % modulus) (h22 : w12 < modulus) (h23 : w12 =
    (115792089237316195423570985008687907853269984665640564039457584007913129639938 - w11) % modulus * w10 % modulus)
    (h24 : w13 < modulus) (h25 : w13 = w3 * w12 % modulus) (h26 : w14 < modulus) (h27 : w14 =
    (115792089237316195423570985008687907853269984665640564039457584007913129639938 - w13) % modulus * w12 % modulus)
    (h28 : w15 < modulus) (h29 : w15 = w3 * w14 % modulus) (h30 : w16 < modulus) (h31 : w16 =
    (115792089237316195423570985008687907853269984665640564039457584007913129639938 - w15) % modulus * w14 % modulus)
    (h32 : w17 < modulus) (h33 : w17 = (modulus - ((w2 + 1) % modulus &&& (modulus - (w2 + 1) % modulus) % modulus)) %
    modulus / ((w2 + 1) % modulus &&& (modulus - (w2 + 1) % modulus) % modulus)) (h34 : w18 = A) (h35 : w18 < modulus)
    (h36 : w19 < modulus) (h37 : w19 = if (w2 + 1) % modulus = 0 then 0 else (modulus-1) % ((w2 + 1) % modulus)) (h38
    : w20 < modulus) (h39 : w20 = if (w2 + 1) % modulus = 0 then 0 else (1 + w19) % modulus % ((w2 + 1) % modulus))
    (h40 : w22 < modulus) (h41 : w22 = (w18 + 1) % modulus * u % modulus) (h42 : w23 < modulus) (h43 : w23 = if (w2 +
    1) % modulus = 0 then 0 else w22 % ((w2 + 1) % modulus)) (h44 : w24 < modulus) (h45 : w24 = u * ((w18 + 1) %
    modulus) % (modulus-1)) (h46 : w26 < modulus) (h47 : w26 = if (w2 + 1) % modulus = 0 then 0 else (((w24 + modulus
    - w22) % modulus + modulus - if w24 < w22 then 1 else 0) % modulus + modulus) % modulus * w20 % ((w2 + 1) %
    modulus)) (h48 : w27 < modulus) (h49 : w27 = ((w2 + 1) % modulus * if ((w2 + 1) % modulus + modulus - w26) %
    modulus ≤ w23 then 1 else 0) % modulus) (h50 : w28 < modulus) (h51 : w28 = (1 + w17) % modulus * (((((w24 +
    modulus - w22) % modulus + modulus - if w24 < w22 then 1 else 0) % modulus + modulus) % modulus + modulus - if w22
    < ((w23 + w26) % modulus + modulus - w27) % modulus then 1 else 0) % modulus) % modulus) (h52 : w29 < modulus)
    (h53 : w29 = (w22 + modulus - ((w23 + w26) % modulus + modulus - w27) % modulus) % modulus / ((w2 + 1) % modulus
    &&& (modulus - (w2 + 1) % modulus) % modulus)) (h54 : w30 < modulus) (h55 : w30 = w16 * (w28 ||| w29) % modulus)
    (h56 : A ≤ 1000000000000000000000000000) (h57 : T ≤ A) :
    u*(A+1)/(T+1) < modulus → w30 = u*(A+1)/(T+1) := by
  condensed; intro fits; core_arith
-- Without that the result is only its low word.
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (T u w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 A w19 w20 w22 w23 w24 w26 w27 w28 w29 w30 :
    Nat) (h0 : T < modulus) (h1 : u < modulus) (h2 : w2 = T) (h3 : w2 < modulus) (h4 : w3 < modulus) (h5 : w3 = (w2 +
    1) % modulus / ((w2 + 1) % modulus &&& (modulus - (w2 + 1) % modulus) % modulus)) (h6 : w4 < modulus) (h7 : w4 =
    w3 * 3 % modulus) (h8 : w5 < modulus) (h9 : w5 = w3 * (2 ^^^ w4) % modulus) (h10 : w6 < modulus) (h11 : w6 =
    (115792089237316195423570985008687907853269984665640564039457584007913129639938 - w5) % modulus * (2 ^^^ w4) %
    modulus) (h12 : w7 < modulus) (h13 : w7 = w3 * w6 % modulus) (h14 : w8 < modulus) (h15 : w8 =
    (115792089237316195423570985008687907853269984665640564039457584007913129639938 - w7) % modulus * w6 % modulus)
    (h16 : w9 < modulus) (h17 : w9 = w3 * w8 % modulus) (h18 : w10 < modulus) (h19 : w10 =
    (115792089237316195423570985008687907853269984665640564039457584007913129639938 - w9) % modulus * w8 % modulus)
    (h20 : w11 < modulus) (h21 : w11 = w3 * w10 % modulus) (h22 : w12 < modulus) (h23 : w12 =
    (115792089237316195423570985008687907853269984665640564039457584007913129639938 - w11) % modulus * w10 % modulus)
    (h24 : w13 < modulus) (h25 : w13 = w3 * w12 % modulus) (h26 : w14 < modulus) (h27 : w14 =
    (115792089237316195423570985008687907853269984665640564039457584007913129639938 - w13) % modulus * w12 % modulus)
    (h28 : w15 < modulus) (h29 : w15 = w3 * w14 % modulus) (h30 : w16 < modulus) (h31 : w16 =
    (115792089237316195423570985008687907853269984665640564039457584007913129639938 - w15) % modulus * w14 % modulus)
    (h32 : w17 < modulus) (h33 : w17 = (modulus - ((w2 + 1) % modulus &&& (modulus - (w2 + 1) % modulus) % modulus)) %
    modulus / ((w2 + 1) % modulus &&& (modulus - (w2 + 1) % modulus) % modulus)) (h34 : w18 = A) (h35 : w18 < modulus)
    (h36 : w19 < modulus) (h37 : w19 = if (w2 + 1) % modulus = 0 then 0 else (modulus-1) % ((w2 + 1) % modulus)) (h38
    : w20 < modulus) (h39 : w20 = if (w2 + 1) % modulus = 0 then 0 else (1 + w19) % modulus % ((w2 + 1) % modulus))
    (h40 : w22 < modulus) (h41 : w22 = (w18 + 1) % modulus * u % modulus) (h42 : w23 < modulus) (h43 : w23 = if (w2 +
    1) % modulus = 0 then 0 else w22 % ((w2 + 1) % modulus)) (h44 : w24 < modulus) (h45 : w24 = u * ((w18 + 1) %
    modulus) % (modulus-1)) (h46 : w26 < modulus) (h47 : w26 = if (w2 + 1) % modulus = 0 then 0 else (((w24 + modulus
    - w22) % modulus + modulus - if w24 < w22 then 1 else 0) % modulus + modulus) % modulus * w20 % ((w2 + 1) %
    modulus)) (h48 : w27 < modulus) (h49 : w27 = ((w2 + 1) % modulus * if ((w2 + 1) % modulus + modulus - w26) %
    modulus ≤ w23 then 1 else 0) % modulus) (h50 : w28 < modulus) (h51 : w28 = (1 + w17) % modulus * (((((w24 +
    modulus - w22) % modulus + modulus - if w24 < w22 then 1 else 0) % modulus + modulus) % modulus + modulus - if w22
    < ((w23 + w26) % modulus + modulus - w27) % modulus then 1 else 0) % modulus) % modulus) (h52 : w29 < modulus)
    (h53 : w29 = (w22 + modulus - ((w23 + w26) % modulus + modulus - w27) % modulus) % modulus / ((w2 + 1) % modulus
    &&& (modulus - (w2 + 1) % modulus) % modulus)) (h54 : w30 < modulus) (h55 : w30 = w16 * (w28 ||| w29) % modulus)
    (h56 : A ≤ 1000000000000000000000000000) (h57 : T ≤ A) :
    w30 = u*(A+1)/(T+1) := by
  condensed; core_arith

-- What a test says about an input behind such a division has no operation to stand for it. It has to stay too:
-- the facts have it put in, and the goal does not.
example (T u w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 A w19 w20 w22 w23 w24 w26 w27 w28 w29 w30 z :
    Nat) (h0 : T < modulus) (h1 : u < modulus) (h2 : w2 = T) (h3 : w2 < modulus) (h4 : w3 < modulus) (h5 : w3 = (w2 +
    1) % modulus / ((w2 + 1) % modulus &&& (modulus - (w2 + 1) % modulus) % modulus)) (h6 : w4 < modulus) (h7 : w4 =
    w3 * 3 % modulus) (h8 : w5 < modulus) (h9 : w5 = w3 * (2 ^^^ w4) % modulus) (h10 : w6 < modulus) (h11 : w6 =
    (115792089237316195423570985008687907853269984665640564039457584007913129639938 - w5) % modulus * (2 ^^^ w4) %
    modulus) (h12 : w7 < modulus) (h13 : w7 = w3 * w6 % modulus) (h14 : w8 < modulus) (h15 : w8 =
    (115792089237316195423570985008687907853269984665640564039457584007913129639938 - w7) % modulus * w6 % modulus)
    (h16 : w9 < modulus) (h17 : w9 = w3 * w8 % modulus) (h18 : w10 < modulus) (h19 : w10 =
    (115792089237316195423570985008687907853269984665640564039457584007913129639938 - w9) % modulus * w8 % modulus)
    (h20 : w11 < modulus) (h21 : w11 = w3 * w10 % modulus) (h22 : w12 < modulus) (h23 : w12 =
    (115792089237316195423570985008687907853269984665640564039457584007913129639938 - w11) % modulus * w10 % modulus)
    (h24 : w13 < modulus) (h25 : w13 = w3 * w12 % modulus) (h26 : w14 < modulus) (h27 : w14 =
    (115792089237316195423570985008687907853269984665640564039457584007913129639938 - w13) % modulus * w12 % modulus)
    (h28 : w15 < modulus) (h29 : w15 = w3 * w14 % modulus) (h30 : w16 < modulus) (h31 : w16 =
    (115792089237316195423570985008687907853269984665640564039457584007913129639938 - w15) % modulus * w14 % modulus)
    (h32 : w17 < modulus) (h33 : w17 = (modulus - ((w2 + 1) % modulus &&& (modulus - (w2 + 1) % modulus) % modulus)) %
    modulus / ((w2 + 1) % modulus &&& (modulus - (w2 + 1) % modulus) % modulus)) (h34 : w18 = (A + z) % modulus) (h35 : w18 < modulus)
    (h36 : w19 < modulus) (h37 : w19 = if (w2 + 1) % modulus = 0 then 0 else (modulus-1) % ((w2 + 1) % modulus)) (h38
    : w20 < modulus) (h39 : w20 = if (w2 + 1) % modulus = 0 then 0 else (1 + w19) % modulus % ((w2 + 1) % modulus))
    (h40 : w22 < modulus) (h41 : w22 = (w18 + 1) % modulus * u % modulus) (h42 : w23 < modulus) (h43 : w23 = if (w2 +
    1) % modulus = 0 then 0 else w22 % ((w2 + 1) % modulus)) (h44 : w24 < modulus) (h45 : w24 = u * ((w18 + 1) %
    modulus) % (modulus-1)) (h46 : w26 < modulus) (h47 : w26 = if (w2 + 1) % modulus = 0 then 0 else (((w24 + modulus
    - w22) % modulus + modulus - if w24 < w22 then 1 else 0) % modulus + modulus) % modulus * w20 % ((w2 + 1) %
    modulus)) (h48 : w27 < modulus) (h49 : w27 = ((w2 + 1) % modulus * if ((w2 + 1) % modulus + modulus - w26) %
    modulus ≤ w23 then 1 else 0) % modulus) (h50 : w28 < modulus) (h51 : w28 = (1 + w17) % modulus * (((((w24 +
    modulus - w22) % modulus + modulus - if w24 < w22 then 1 else 0) % modulus + modulus) % modulus + modulus - if w22
    < ((w23 + w26) % modulus + modulus - w27) % modulus then 1 else 0) % modulus) % modulus) (h52 : w29 < modulus)
    (h53 : w29 = (w22 + modulus - ((w23 + w26) % modulus + modulus - w27) % modulus) % modulus / ((w2 + 1) % modulus
    &&& (modulus - (w2 + 1) % modulus) % modulus)) (h54 : w30 < modulus) (h55 : w30 = w16 * (w28 ||| w29) % modulus)
    (h56 : A ≤ 1000000000000000000000000000) (h58 : 0 = z) (h59 : z < modulus) (h57 : T ≤ A) :
    u*(A+z+1)/(T+1) < modulus → w30 = u*(A+z+1)/(T+1) ∧ z = 0 := by
  condensed; intro fits; core_arith

-- Two tests compare two numbers of two words, and the path has a fact for each.
example (x y z : Nat) (_ : x*y/modulus ≤ z/modulus) (_ : ¬(z/modulus = x*y/modulus ∧ z%modulus < x*y%modulus)) :
    x*y ≤ z := by condensed; assumption

-- The fee on the difference of two numbers. The code computes the difference as two words, the fee with a wide product,
-- and divides by a constant with its inverse. The difference has an equation for both words, whose operations (`e`) may
-- stand behind their uses. It comes first all the same, its high word is 0, and the fee is a quotient.
example (F x q y f lo hi p1 p2 p3 t1 t2 m1 m2 c r a e : Nat) (_ : F ≤ 5000000000) (_ : x ≤ 1000000000000000000000000000000)
    (bq : q ≤ 10000000000000000000000000000000) (by' : y ≤ 10000000000000000000000000000000) (blo : lo < modulus) (bhi : hi < modulus) (bf : f < modulus) (_ : f = 3*F % modulus)
    (whole : lo + hi*modulus = if q < e then e - q else q - e)
    (_ : p1 < modulus) (_ : p1 = f>>>3 * hi % modulus) (_ : p2 < modulus) (_ : p2 = f>>>3 * lo % (modulus-1)) (_ : p3 < modulus) (_ : p3 = f>>>3 * lo % modulus)
    (_ : t1 < modulus) (_ : t1 = (((p2 + modulus - p3) % modulus + modulus - if p2 < p3 then 1 else 0) % modulus + p1) % modulus / 10000000000)
    (_ : 0 = t1)
    (_ : t2 < modulus) (_ : t2 = t1 * 10000000000 % modulus) (_ : m1 < modulus) (_ : m1 = p3 % 10000000000)
    (_ : m2 < modulus) (_ : m2 = ((((p2 + modulus - p3) % modulus + modulus - if p2 < p3 then 1 else 0) % modulus + p1) % modulus + modulus - t2) % modulus * 3129639936 % 10000000000)
    (_ : c < modulus) (_ : c = (10000000000 * if ((modulus+10000000000) - m2) % modulus ≤ m1 then 1 else 0) % modulus)
    (_ : r < modulus) (_ : r = 81863965147246757098411786939990848674991852293977863475845059238470645849929 * (((p3 + modulus - ((m1 + m2) % modulus + modulus - c) % modulus) % modulus) >>> 10 ||| ((((((p2 + modulus - p3) % modulus + modulus - if p2 < p3 then 1 else 0) % modulus + p1) % modulus + modulus - t2) % modulus + modulus - if p3 < ((m1 + m2) % modulus + modulus - c) % modulus then 1 else 0) % modulus) <<< 246 % modulus) % modulus)
    (_ : ¬(x < r ∧ t1 = 0)) (_ : a < modulus) (_ : e < modulus) (_ : e = (y + a) % modulus) (_ : a = q*0) :
    3*F/8*(if q < y then y - q else q - y)/10000000000 ≤ x := by condensed; assumption

-- A test for equality with a large number in it is no part of a sequence. Its instance is not compared with that of `<`.
example (a y r : Nat) (_ : a < modulus) (_ : y < modulus)
    (_ : r = (y + modulus - if (a + 315360000000) % modulus = 0 then 1 else 0) % modulus) (_ : a = 0) : r = y := by core_arith

-- The high word of a number that fits into one word.
example (lo up x f : Nat) (_ : f ≤ 5000000000) (_ : x ≤ 2^224) (_ : lo + up*115792089237316195423570985008687907853269984665640564039457584007913129639936 = x)
    (_ : lo*(3*f/8) ≤ 7) : up = 0 := by condensed; assumption

-- A rule of the contract stands before the test that decides its condition, since the word that the test reads comes later.
example (debt : Nat → Nat) (b c w : Nat) (_ : ¬debt b = 0 → 1000 ≤ c) (_ : w = debt b) (_ : ¬w = 0) : 1000 ≤ c := by
  condensed; assumption
-- The borrow of a price of two words less one needs what the rule says.
example (debt : Nat → Nat) (b c p w x hi : Nat) (_ : ¬debt b = 0 → ¬c = 0) (_ : w = debt b) (_ : ¬w = 0) (_ : ¬p = 0)
    (_ : c < modulus) (_ : p < modulus)
    (_ : hi = (c*p/modulus + modulus - if c*p % modulus = 0 then 1 else 0) % modulus) (_ : x < hi) :
    x < (c*p-1)/modulus := by condensed; assumption

theorem as_difference (a b : Nat) : (b < a) = ¬a-b = 0 := by apply propext; omega

open Lean Elab Tactic Meta in
/-- From `h : b < a` comes the bound `1 ≤ a - b`, noted like those that take the solver, and then the fact `¬a - b = 0` stands
in place of `h`. It is read again. Then the facts still have to say `b < a`. -/
elab "reads_again " h:term : tactic => withMainContext do
  let h ← Elab.Term.elabTerm h none
  let some (b,a) := rel? (← instantiateMVars (← inferType h)) ``LT.lt | throwError "not of the form b < a"
  let g ← getMainGoal
  let saved ← saveState
  let run : M (Array Expr) := do
    let some g ← learn g (← inferType h) h | throwError "the fact is a contradiction"
    let some g ← g.withContext do
        let fact := (← get).facts.back!
        let note ← mkExpectedTypeHint (← mkAppM ``Nat.sub_pos_of_lt #[fact]) (mkNatLE (mkNatLit 1) (mkNatSub a b))
        modify fun s => {s with facts := s.facts.push note}
        let rule ← mkAppM ``as_difference #[a,b]
        let some (_,_,new) := (← inferType rule).eq? | throwError "no equation"
        replaceFact g fact {expr := new, proof? := rule} #[]
      | throwError "the facts contradict each other"
    let some g ← g.withContext do
        let new := (← get).facts.back!
        let (r,notes) ← readAgain new (← instantiateMVars (← inferType new))
        replaceFact g new r notes
      | throwError "the facts contradict each other"
    -- as `condense` does it: only what is a fact gets into the context, and the notes do not
    g.withContext do ((← get).facts.filter (·.isFVar)).mapM fun f => do instantiateMVars (← inferType f)
  let left ← run.run' {}
  saved.restore
  let goal ← mkArrowN left (← mkAppM ``LT.lt #[b,a])
  let goal ← mkFreshExprMVar goal
  let (_,g) ← (← goal.mvarId!.clear h.fvarId!).intros
  setGoals [g,← getMainGoal]

example (a b : Nat) (h : b < a) : True := by
  reads_again h
  · omega
  · trivial
example (a b c d : Nat) (h : b*c < a+d) : True := by
  reads_again h
  · omega
  · trivial

-- Two searches for the same number: without a fee the second level is the first one.
example (a b x y fee : Nat) (_ : fee = 0)
    (_ : Math.Top (⟨[0,27*b,0,0,1],0,a*b⟩ : Math.Convex).Below x) (_ : x*(27*b + x*(x*x)) ≤ a*b)
    (_ : Math.Top (⟨[0,27*(b-fee),0,0,1],0,a*(b-fee)⟩ : Math.Convex).Below y) (_ : y*(27*b + y*(y*y)) ≤ a*(b-fee))
    (_ : 0 < x) : 0 < y := by condensed; core_arith

-- The bound of a rate that is computed stands in no fact, only the bound of what it is computed from.
example (R d F : Nat) (_ : F ≤ 5000) (_ : 0 < R) (_ : d ≤ R) : ¬ R - 3*F/8*d/10000 = 0 := by core_arith

-- A balance after a fee is not zero. That the balance itself is not zero is known only from the product of all balances.
example (R R1 R2 A T b D rate : Nat) (_ : rate ≤ 5000000000) (_ : b < T)
    (_ : 1208925819614629174706175 < 27000000000000000000000000*(R2*(R*(R1*(A*3-1))))) :
    ¬ R - (3*rate/8*(if (R + R*((D*(T-b)+(T-b)-1)/T))/(1+D) < R then R - (R + R*((D*(T-b)+(T-b)-1)/T))/(1+D)
      else (R + R*((D*(T-b)+(T-b)-1)/T))/(1+D) - R))/10000000000 = 0 := by core_arith
-- With a fee of all that is there it can be zero.
example : ¬ ∀ R d F : Nat, F ≤ 27000 → 0 < R → d ≤ R → ¬ R - 3*F/8*d/10000 = 0 := fun h => h 8 8 26700 (by decide) (by decide) (by decide) (by decide)

-- A least number that is not zero does not allow zero. One factor is zero, and nothing says which.
example (r0 r1 r2 A n : Nat) (_ : r0 = 0 ∨ r1 = 0 ∨ r2 = 0 ∨ r0 + r1 + r2 = 0)
    (_ : Math.IsMin (fun n => (3*A*(r0+r1+r2) + n)*(27*(r0*r1*r2)) ≤ n^4 + 3*A*n*(27*(r0*r1*r2))) n)
    (_ : ¬n = 0) : False := by core_arith

-- The same if the case follows only from what is learned later: by then `r1` and `r2` are positive.
example (r0 r1 r2 A n d w s i y : Nat) (_ : (r0 = 0 ∨ r1 = 0 ∨ r2 = 0) ∨ r0 + (10^12*r1 + 10^12*r2) = 0)
    (_ : Math.IsMin (fun n => (3*A*(r0 + r1*10^12 + r2*10^12) + n)*(27*(r0*(r1*10^12)*(r2*10^12))) ≤
      n^4 + 3*A*n*(27*(r0*(r1*10^12)*(r2*10^12)))) n)
    (_ : d = if n*w = 0 then 0 else 1 + (n*w-1)/s) (_ : i < 3)
    (_ : Math.IsMin (fun n => d^4 + 3*A*d*(27*((if ¬0 = i then r0 else n)*(if ¬1 = i then r1*10^12 else n)*
        (if ¬2 = i then r2*10^12 else n))) ≤
      (3*A*((if ¬0 = i then r0 else n) + (if ¬1 = i then r1*10^12 else n) + (if ¬2 = i then r2*10^12 else n)) + d)*
        (27*((if ¬0 = i then r0 else n)*(if ¬1 = i then r1*10^12 else n)*(if ¬2 = i then r2*10^12 else n)))) y)
    (_ : ¬n = 0) : False := by core_arith

-- A fact that has a shorter form by now does not stay in its first one.
example (lo up x g : Nat) (_ : x ≤ 2^224) (_ : lo + up*115792089237316195423570985008687907853269984665640564039457584007913129639936 = x) (h : (up*g + lo) % 1000 ≤ 7) :
    x % 1000 ≤ 7 := by
  condensed
  fail_if_success (have : (up*g + lo) % 1000 ≤ 7 := by assumption)
  assumption

-- The remainder of a product whose factors stand in another order.
example (a b k : Nat) (_ : b ≤ 2^100) (_ : a ≤ 2^100) (_ : k ≤ 5) (h : flag (a*b < b*a % 10000000000) = k) : k = 0 := by
  condensed; assumption

-- The fee of a pool. The code computes the difference in two words and divides by the inverse of 5^10, and the
-- specification states the same fee with other factors first.
set_option maxHeartbeats 60000 in
example (f r q d w i up lo : Nat) (_ : f ≤ 5000000000) (_ : r ≤ 10^18) (_ : q ≤ d) (_ : w ≤ 2^200)
    (_ : lo + up*115792089237316195423570985008687907853269984665640564039457584007913129639936 =
      if (1000000000000*r + 1000000000000*(r*q))/(1+d) < if i = 1 then w+1 else r*1000000000000 then
        (if i = 1 then w+1 else r*1000000000000) - (1000000000000*r + 1000000000000*(r*q))/(1+d)
      else (1000000000000*r + 1000000000000*(r*q))/(1+d) - if i = 1 then w+1 else r*1000000000000)
    (_ : r*1000000000000 < 81863965147246757098411786939990848674991852293977863475845059238470645849929 *
      (113078212145816597093331040047546785012958969400039613319782796882727665664 *
          (up*(3*f/8) + lo*(3*f/8)/modulus - flag (lo*(3*f/8) % modulus <
            (3129639936*((up*(3*f/8) + lo*(3*f/8)/modulus) % modulus) + lo*(3*f/8) % modulus) % 10000000000)) +
        (lo*(3*f/8) % modulus + modulus -
          (3129639936*((up*(3*f/8) + lo*(3*f/8)/modulus) % modulus) + lo*(3*f/8) % modulus) % 10000000000) % modulus / 1024) %
      modulus)
    (_ : (if (1000000000000*r + 1000000000000*(r*q))/(1+d) < if i = 1 then w+1 else r*1000000000000 then
        (if i = 1 then w+1 else r*1000000000000) - (1000000000000*r + 1000000000000*(r*q))/(1+d)
      else (1000000000000*r + 1000000000000*(r*q))/(1+d) - if i = 1 then w+1 else r*1000000000000) *
        (f*3/8) / 10000000000 ≤ r*1000000000000) : False := by core_arith
-- The same with a bound that says so: the least number is above a positive one.
example (r0 r1 r2 A n w : Nat) (_ : r2 = 0) (_ : 0 < w) (_ : w ≤ n)
    (_ : Math.IsMin (fun n => (3*A*(r0+r1+r2) + n)*(27*(r0*(r1*10^12)*(r2*10^12))) ≤ n^4 + 3*A*n*(27*(r0*(r1*10^12)*(r2*10^12)))) n) :
    False := by core_arith
-- Two messages are no numbers: the facts have to contradict each other.
example (m k : List Nat) (r0 r1 r2 A n w : Nat) (_ : r2 = 0) (_ : 0 < w) (_ : w ≤ n)
    (_ : Math.IsMin (fun n => (3*A*(r0+r1+r2) + n)*(27*(r0*(r1*10^12)*(r2*10^12))) ≤ n^4 + 3*A*n*(27*(r0*(r1*10^12)*(r2*10^12)))) n) :
    m = k := by core_arith
/-- error: core_arith -/
#guard_msgs (error, substring := true) in
example (m k : List Nat) (n w : Nat) (_ : 0 < w) (_ : w ≤ n) : m = k := by core_arith
/-- error: core_arith -/
#guard_msgs (error, substring := true) in
example (r0 r1 r2 A n w : Nat) (_ : 0 < w) (_ : w ≤ n)
    (_ : Math.IsMin (fun n => (3*A*(r0+r1+r2) + n)*(27*(r0*(r1*10^12)*(r2*10^12))) ≤ n^4 + 3*A*n*(27*(r0*(r1*10^12)*(r2*10^12)))) n) :
    False := by core_arith

/-! Which facts are tests of a guess. -/

open Lean Meta Elab Tactic in
/-- The facts of the context that the normal form leaves out as tests of guesses are exactly the named ones. -/
elab "leaves_out" names:(ppSpace colGt ident)* : tactic => withMainContext do
  let mut facts := #[]
  for d in ← getLCtx do
    unless d.isImplementationDetail do if ← isProp d.type then facts := facts.push d
  let order := (← getLCtx).foldl (fun (m : VarMap Nat) d => m.insert d.fvarId d.index) {}
  let out := (rejected (facts.map (·.type)) (← getMainTarget) (order.getD · 0)).map fun i => facts[i]!.userName
  unless out.qsort Name.lt == (names.map (·.getId)).qsort Name.lt do throwError "left out: {out}"

-- Behind a solver the code computes two distances of two words, tests a guess and starts another solver. The
-- equation of the second distance has nothing in common with the first test, but it is no test of a guess: it is all
-- that is known about its two words.
example (x y d a1 a2 a3 a4 a5 lo1 hi1 b1 b2 b3 b4 b5 lo2 hi2 c1 c2 c3 c4 c5 z : Nat)
    (_ : Math.Top (fun n => n*n ≤ x) d)
    (_ : a1 = x*d % modulus) (_ : a2 = a1/(1+d)) (_ : a3 = a2+1) (_ : a4 = a3*y % modulus) (_ : a5 = a4/7)
    (_ : lo1 + hi1*modulus = if a5 < x then x - a5 else a5 - x) (_ : a5*a5 ≤ y)
    (_ : b1 = y*d % modulus) (_ : b2 = b1/(1+d)) (_ : b3 = b2+1) (_ : b4 = b3*x % modulus) (_ : b5 = b4/7)
    (_ : lo2 + hi2*modulus = if b5 < y then y - b5 else b5 - y)
    (_ : c1 = d*d % modulus) (_ : c2 = c1*x % modulus) (_ : c3 = c2+1) (_ : c4 = c3*y % modulus) (_ : c5 = c4/3)
    (guess : ¬c5*c5 ≤ x)
    (_ : Math.Top (fun n => n*n ≤ y) z) : True := by leaves_out guess; trivial

-- Between two solvers the code tests that a fee is at most the reserve `r`. It computes the fee for the test in another
-- way than for the subtraction, so the test shares no number with what follows. But without it nothing says that the
-- subtraction does not wrap.
example (x y r d a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 c z : Nat)
    (_ : Math.Top (fun n => n*n ≤ x) d)
    (_ : a1 = x*d % modulus) (_ : a2 = a1/(1+d)) (_ : a3 = a2+1) (_ : a4 = a3*y % modulus) (_ : a5 = a4/7)
    (_ : a5*a5 ≤ y)
    (_ : b1 = y*d % modulus) (_ : b2 = b1/(1+d)) (_ : b3 = b2+1) (_ : b4 = b3*x % modulus) (_ : b5 = b4/7)
    (fee : b5 ≤ r) (_ : c = (r + modulus - y*d/7) % modulus)
    (_ : Math.Top (fun n => n*n ≤ c) z) : c = c := by leaves_out; rfl

-- The same if only a test behind the last solver subtracts the fee: the code compares the result with the reserve less
-- the fee, and pays nothing if it is not smaller.
example (x y r d a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 z : Nat)
    (_ : Math.Top (fun n => n*n ≤ x) d)
    (_ : a1 = x*d % modulus) (_ : a2 = a1/(1+d)) (_ : a3 = a2+1) (_ : a4 = a3*y % modulus) (_ : a5 = a4/7)
    (_ : a5*a5 ≤ y)
    (_ : b1 = y*d % modulus) (_ : b2 = b1/(1+d)) (_ : b3 = b2+1) (_ : b4 = b3*x % modulus) (_ : b5 = b4/7)
    (fee : b5 ≤ r) (_ : Math.Top (fun n => n*n ≤ y) z)
    (nothing : ¬z+1 < (r + modulus - y*d/7) % modulus) : True := by leaves_out; trivial

-- The same if the code computes the difference before, to choose between two of them.
example (x y r d a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 c z : Nat)
    (_ : Math.Top (fun n => n*n ≤ x) d)
    (_ : a1 = x*d % modulus) (_ : a2 = a1/(1+d)) (_ : a3 = a2+1) (_ : a4 = a3*y % modulus) (_ : a5 = a4/7)
    (_ : a5*a5 ≤ y)
    (_ : b1 = y*d % modulus) (_ : b2 = b1/(1+d)) (_ : b3 = b2+1) (_ : b4 = b3*x % modulus) (_ : b5 = b4/7)
    (fee : b5 ≤ r) (_ : Math.Top (fun n => n*n ≤ y) z)
    (_ : c = (r + modulus - y*d/7) % modulus)
    (nothing : ¬z+1 < c) : True := by leaves_out; trivial

-- The same if the code computes this fee in many steps, so that the last test is itself a long one.
example (x y r d a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 c1 c2 c3 c4 c5 z : Nat)
    (_ : Math.Top (fun n => n*n ≤ x) d)
    (_ : a1 = x*d % modulus) (_ : a2 = a1/(1+d)) (_ : a3 = a2+1) (_ : a4 = a3*y % modulus) (_ : a5 = a4/7)
    (_ : a5*a5 ≤ y)
    (_ : b1 = y*d % modulus) (_ : b2 = b1/(1+d)) (_ : b3 = b2+1) (_ : b4 = b3*x % modulus) (_ : b5 = b4/7)
    (fee : b5 ≤ r) (_ : Math.Top (fun n => n*n ≤ y) z)
    (_ : c1 = y*d % modulus) (_ : c2 = c1/(1+d)) (_ : c3 = c2+1) (_ : c4 = c3*x % modulus) (_ : c5 = c4/7)
    (nothing : ¬z+1 < (r + modulus - c5) % modulus) : True := by leaves_out; trivial

-- Two solvers with the same condition find the same number, here the value of a pool before and after a fee of zero.
example (x y fee a b : Nat) (_ : fee = 0) (_ : y = x - fee) (_ : Math.Top (fun n => n*n ≤ x) a) (_ : a*a ≤ x)
    (_ : Math.Top (fun n => n*n ≤ y) b) (_ : b*b ≤ y) : b = a := by condensed; assumption

-- The code compares the result of the last solver with a number from before it. This is no test of a guess for this
-- solver, since it names the result: here it says that nothing is paid. The same test of a guess is left out.
example (x y d a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 z : Nat)
    (_ : Math.Top (fun n => n*n ≤ x) d)
    (_ : a1 = x*d % modulus) (_ : a2 = a1/(1+d)) (_ : a3 = a2+1) (_ : a4 = a3*y % modulus) (_ : a5 = a4/7) (_ : a5*a5 ≤ y)
    (_ : b1 = y*d % modulus) (_ : b2 = b1/(1+d)) (_ : b3 = b2+1) (_ : b4 = b3*x % modulus) (_ : b5 = b4/7)
    (guess : ¬b5*b5 ≤ x)
    (_ : Math.Top (fun n => n*n ≤ y) z)
    (nothing : ¬(z ≤ (z+1)%modulus ∧ (z+1)%modulus < b5)) : True := by leaves_out guess; trivial

/-! A finished part of a proof becomes a theorem of its own. -/

open Lean Meta Elab Command in
/-- What it rests on stays in sight, and a hole is never put under another name. -/
elab "check_seal" : command => liftTermElabM do
  let long (last : Expr) : MetaM (Expr × Expr) := do
    let mut (p,t) := (last,← inferType last)
    for i in [0:900] do
      let q ← mkEqRefl (mkNatLit i)
      (p,t) := (← mkAppM ``And.intro #[q,p],mkAnd (← inferType q) t)
    return (p,t)
  withLocalDeclD `n (mkConst ``Nat) fun n => withLocalDeclD `h (mkNatEq n (mkNatLit 7)) fun h => do
    let (p,t) ← long h
    let e ← Seal.sealed p t
    unless e.getAppFn.isConst && e.getAppArgs == #[n,h] do throwError "not sealed"
    unless ← isDefEq (← inferType e) t do throwError "another statement"
    let (p,t) ← long (mkApp (mkConst ``Classical.em) (mkNatEq n n))
    let some name := (← Seal.sealed p t).getAppFn.constName? | throwError "not sealed"
    unless (← collectAxioms name).contains ``Classical.choice do throwError "an axiom is out of sight"
    let (p,t) ← long (← mkSorry (mkNatEq n n) true)
    if (← Seal.sealed p t) != p then throwError "a hole is sealed"
check_seal

/-! ### Two numbers of two words, multiplied -/

-- The code adds the products of the words by columns, and the three upper words of the result are zero.
example (P Q u v h x r y z t s cu cv cy cz ct cs w q : Nat) (hP : P < modulus*modulus) (hQ : Q < modulus*modulus)
    (hu : u = P%modulus*(Q/modulus)%modulus) (hv : v = P/modulus*(Q%modulus)%modulus) (hh : h = P%modulus*(Q%modulus)/modulus)
    (hx : x = (u + h)%modulus) (hr : r = (x + v)%modulus) (h1 : cu = if x < u then 1 else 0) (h2 : cv = if r < v then 1 else 0)
    (hy : y = (P/modulus*(Q%modulus)/modulus + P%modulus*(Q/modulus)/modulus)%modulus)
    (hz : z = (P/modulus*(Q/modulus)%modulus + y)%modulus) (ht : t = (cu + z)%modulus) (hs : s = (cv + t)%modulus)
    (h3 : cy = if y < P/modulus*(Q%modulus)/modulus then 1 else 0) (h4 : cz = if z < P/modulus*(Q/modulus)%modulus then 1 else 0)
    (h5 : ct = if t < cu then 1 else 0) (h6 : cs = if s < cv then 1 else 0)
    (hw : w = (cz + (P/modulus*(Q/modulus)/modulus + cy)%modulus)%modulus) (hq : q = ((w + ct)%modulus + cs)%modulus)
    (e1 : r = 0) (e2 : s = 0) (e3 : q = 0) : P*Q < modulus := by core_arith

/-! ### Numbers of three words -/

-- A carry and the part above it.
example (x y : Nat) (_ : x*y/2^256 < 2^256) :
    EVM.flag ((1+x*y)/2^256%2^256 < x*y/2^256) = (1+x*y)/2^512 := by core_arith
example (x y : Nat) (_ : x < 2^256) :
    EVM.flag (x*y/2^256%2^256 < x*(y/2^256)%2^256) + (x*(y/2^256%2^256)/2^256 + x*(y/2^512)) = x*y/2^512 := by
  core_arith
-- The same with a common factor.
example (x y z k : Nat) (_ : x < 2^256) (_ : z < 2^256) :
    k*EVM.flag ((x*y+z)/2^256%2^256 < x*(y/2^256)%2^256) + k*(x*(y/2^256)/2^256) = k*((x*y+z)/2^512) := by core_arith
example (a b k c : Nat) : k*((a%2^256*b+c)/2^256) + (c + k*(b*(a/2^256))) = k*((a*b+c)/2^256) + c := by core_arith
-- A product and its expansion have the same quotient.
example (d x : Nat) : ((x + (1+(2*d+d*d))%2^256)/2^256) + (1+d)*(1+d)/2^256 = (x+(1+d)^2)/2^256 := by core_arith
-- The borrow of a difference when one side has no third word.
example (u v : Nat) (_ : v < 2^512) (_ : v ≤ u) (_ : u < 2^768) :
    (2^256 + u/2^512 - EVM.flag (u/2^256%2^256 = v/2^256 ∧ u%2^256 < v%2^256 ∨ u/2^256%2^256 < v/2^256)) % 2^256
      = (u-v)/2^512 := by core_arith

/-! ### A difference and its expansion -/

example (a b c d : Nat) (_ : 2^256 ≤ 27*(a*(b*(1+c-3*d)))) :
    2^64 < (27*(a*b) + 27*(a*(b*c)) - 81*(a*(b*d)))/2^70 := by core_arith
-- A quotient is less than its divisor by the coefficients.
example (x a b c : Nat) (_ : x < 2^256) (_ : a*c < b) : (x*b+7 - (7+x*(a*c)))/2^256 < b-a*c := by core_arith
example (x a b : Nat) (_ : x < 2^256) : x*a*b/(2^256*1024) < 1 + a*b/1024 := by core_arith

/-! ### Selections -/

-- The solver needs only the bounds of the two selected numbers.
example (i p q v hi : Nat) (_ : i ≤ 1) (_ : 0 < p) (_ : 0 < q) (_ : p ≤ 10^20) (_ : q*10^6 ≤ 10^20)
    (_ : ¬q*10^6 = 0) (l : 1 = hi-v)
    (_ : Math.Octave.Inv (⟨[p ^^^ (p ^^^ q*10^6)*EVM.flag (i = 1),0,1],0,10^12*(p ^^^ (p ^^^ q*10^6)*EVM.flag (i = 1))⟩ : Convex).Below 60 v hi) :
    v < 60 := by core_arith
-- A disjunction among the facts is read again after a case distinction.
example (i : Nat) (r : Nat → Nat) (_ : i ≤ 1) (_ : r 0 ≤ 10^30) (_ : r 1 ≤ 10^30)
    (_ : 7*r i%2^256 ≤ 100 ∨ 2^256-1 < r i) : (if i = 1 then r 1 else 0) ≤ 14 := by core_arith
-- The entries `r i` and `r 0` are the same for `i = 0`, so this has no counterexample.
/-- error: core_arith: the condition is false for r i = 1, r 0 = 0, i = 1 -/
#guard_msgs (error, substring := true) in
example (i : Nat) (r : Nat → Nat) (_ : r 0 = 0) (_ : i ≤ 1) (_ : r i ≤ 1) : r i = 0 := by core_arith

/-! ### Large offsets -/

example (t d : Nat) (_ : t < 2^64) (_ : d ≤ 5184000) : (t + 5184000 - d) % 2^256 + d = t + 5184000 := by core_arith
example (t s : Nat) (_ : t + 86400 ≤ s + 5184000) : t ≤ s + 5097600 := by core_arith
example (t s : Nat) (_ : t + 5184000 ≤ s + 86400) (_ : s < 6000000) : t < 902400 := by core_arith
example (s : Nat) (_ : 5184000 < s + 86400) : 5097600 < s := by core_arith
/-- error: core_arith: the condition is false for t = -/
#guard_msgs (error, substring := true) in
example (t : Nat) (_ : t < 2^256) : t + 5184000 < 2^256 := by core_arith

/-! A new condition joins groups of unknowns. The groups are those that a problem finds again from all its conditions. -/
open Lean in
#eval show MetaM Unit from do
  let mut seed : Nat := 1
  let mut joined : Nat := 0
  for n in [1:12] do
    for _ in [0:20] do
      -- places and unknowns have different numbers, and unknown `n` has no place
      let mut p : Refute.Problem := {
        atoms := Array.replicate (n+1) (mkConst ``True), sources := Array.replicate (n+1) .free
        order := (Array.range n).reverse, tests := Array.replicate n #[], slopes := #[], limits := #[]
        goal := {run := fun _ => true}, pools := #[], sampled := false, loose := false}
      p := {p with slopes := Array.replicate n #[]}.regroup
      for _ in [0:6] do
        let mut uses := #[]
        for _ in [0:3] do
          seed := (seed*48271) % 2147483647
          uses := uses.push (seed % (n+1))
        let old := p.groups.size
        p := p.add {uses, run := fun _ => true}
        if p.groups.size < old then joined := joined+1
        unless p.groups == p.regroup.groups do throwError "{p.groups} instead of {p.regroup.groups}"
  if joined < 100 then throwError "only {joined} conditions joined groups"

/-! ### Problems that `omega` does not finish -/

open Lean Meta in
/-- Whether `omega` would get the hypotheses of a statement. -/
private def given (s : Expr) : MetaM Bool := forallTelescope s fun xs goal => do
  let facts ← xs.toList.filterM fun x => do isProp (← inferType x)
  easy facts goal

open Lean Meta Elab Term in
/-- info: [false, false, false, true, true] -/
#guard_msgs in
run_meta
  -- the only power is `2^256`
  let ask (s : TermElabM Expr) : MetaM Bool := (do given (← Core.transform (← instantiateMVars (← s)) (pre := fun e => do
    if e.isAppOfArity ``HPow.hPow 6 then return .done (mkNatLit EVM.modulus) else return .continue))).run'
  let answers ← [
    -- an equation with a long modulus and a small factor
    ask (do elabTermAndSynthesize (← `(∀ x q : Nat, 3*x = 2^256*q → x ≤ 5)) none),
    -- the same in the case of a conditional and of a difference
    ask (do elabTermAndSynthesize (← `(∀ x y : Nat, y < 2^256 → (if 3*x % 2^256 = 0 then 0 else y) ≤ 7 → x ≤ 5)) none),
    ask (do elabTermAndSynthesize (← `(∀ x y : Nat, y < 2^256 → y - 3*x % 2^256 = 0 → 3*x % 2^256 ≤ y → 2^256 ≤ y+1 → x ≤ 5)) none),
    -- no case has such an equation, or a contradiction rules it out
    ask (do elabTermAndSynthesize (← `(∀ x y : Nat, y < 2^256 → y - x = 0 → y ≤ x)) none),
    ask (do elabTermAndSynthesize (← `(∀ x : Nat, 0 < 3*x % 2^256 → 3*x < 2^256 → (if 3*x % 2^256 = 0 then 0 else x) = x)) none)].mapM id
  logInfo m!"{answers}"

/-! ### A long division that is over -/

-- The low word and the high word of the divisor come from one sum in two orders.
example (v d n q t x : Nat) (_ : t ≤ q) (_ : x = (1000*d + v*997) % 2^256)
    (_ : q = n / (x + (997*v+1000*d)/2^256*2^256)) : t ≤ n / (997*v+1000*d) := by core_arith

-- They come from two sums.
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (v d n q t x : Nat) (_ : t ≤ q) (_ : x = (1000*d + v*996) % 2^256)
    (_ : q = n / (x + (997*v+1000*d)/2^256*2^256)) : t ≤ n / (997*v+1000*d) := by core_arith

/-! ### A cap less a number -/

-- The code computes `10^30-x` as a word, and `2^256+10^30` is one literal there.
example (x y dx dy w : Nat) (_ : x ≤ 10^30) (_ : y ≤ 10^30) (_ : dx < 2^256) (_ : dy < 2^256)
    (_ : dx ≤ (2^256+10^30-x)%2^256) (_ : dy ≤ (2^256+10^30-y)%2^256) (_ : w = (dy+y)%2^256*((dx+x)%2^256)%2^256) :
    Math.Octave.Inv (⟨[0,0,1],0,w⟩ : Convex).Below 105 0 105 := by core_arith
-- Without the cap of the second sum the product can be too large.
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (x y dx dy w : Nat) (_ : x ≤ 10^30) (_ : y ≤ 10^30) (_ : dx < 2^256) (_ : dy < 2^256)
    (_ : dx ≤ (2^256+10^30-x)%2^256) (_ : w = (dy+y)%2^256*((dx+x)%2^256)%2^256) :
    Math.Octave.Inv (⟨[0,0,1],0,w⟩ : Convex).Below 105 0 105 := by core_arith

/-! ### A goal that turns back into itself -/

-- The fact has the difference in an order that is not the normal one. Written like the fact, the goal
-- turned back into what it was, over and over until the limit.
set_option maxHeartbeats 100000 in
example (x y f m : Nat) (_ : ¬ x = 0) (_ : x ≤ 10^20) (_ : f ≤ 100) (_ : y < 1000*x)
    (_ : m ≤ ((if x*1000 ≤ y then 0 else x*1000-y) - (f*if x*1000 ≤ y then 0 else x*1000-y)/100)/7) :
    m ≤ (1000*x-y-(1000*x-y)*f/100)/7 := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (x y f m : Nat) (_ : ¬ x = 0) (_ : x ≤ 10^20) (_ : f ≤ 100) (_ : y < 1000*x)
    (_ : m ≤ ((if x*1000 ≤ y then 0 else x*1000-y) - (f*if x*1000 ≤ y then 0 else x*1000-y)/100)/7) :
    m < (1000*x-y-(1000*x-y)*f/100)/7 := by core_arith
-- The payout of a constant-product trade: the code with its selections and words against exact numbers.
set_option maxHeartbeats 200000 in
set_option exponentiation.threshold 4096 in
example (j amount minimum r0 r1 r2 a1 fee w7 w8 w9 w11 w12 w13 w16 w18 w19 w22 w23 w24 v5 v4 v3 v2 v1 v0 : Nat)
    (hj : j ≤ 2) (n0 : ¬ j = 0) (n1 : ¬ j = 1) (ha : amount < 2^256)
    (p0 : ¬ 0 = r0) (p1 : ¬ 0 = r1) (p2 : ¬ 0 = r2) (hf : fee ≤ 10^10)
    (c1 : (r1 + a1) * 10^12 ≤ 10^30) (c2 : r2 * 10^12 ≤ 10^30)
    (cap : ¬ 10^30 < (r1 + a1 + amount) * 10^12)
    (h7 : w7 = 10^12 * r2 % 2^256) (h8 : w8 = 10^12 * r1 % 2^256)
    (h9 : w9 = (w7 ^^^ w8) % 2^256)
    (h11 : w11 = ((w7 ^^^ w8) * if 1 = j then 1 else 0) % 2^256)
    (h12 : w12 = (if j = 0 then 1 else 0) * (w7 ^^^ w11 ^^^ r0) % 2^256)
    (h19 : w19 = (1000000000001 * if j = 0 then 1 else 0) % 2^256)
    (h13 : w13 = (w7 ^^^ w9) * (w7 ^^^ w11 ^^^ w12) % 2^256)
    (h16 : w16 = amount * 10^12 % 2^256)
    (h18 : w18 = w13 / (((w7 ^^^ w9) + w16) % 2^256)) (lt : w18 < w7 ^^^ w11 ^^^ w12)
    (h22 : w22 = ((w7 ^^^ w11 ^^^ w12) + 2^256 - w18) % 2^256 * fee % 2^256) (h23 : w23 = w22 / 10^10)
    (h24 : w24 = (((w7 ^^^ w11 ^^^ w12) + 2^256 - w18) % 2^256 + 2^256 - w23) % 2^256 / (10^12 ^^^ w19))
    (e5 : v5 = r1 * 10^12) (e4 : v4 = r2 * 10^12) (e3 : v3 = v4 * v5 / (v5 + amount * 10^12))
    (e2 : v2 = if (if ¬j = 0 then if ¬j = 1 then if v3 < v4 then 1 else 0 else if v3 < v5 then 1 else 0
        else if v3 < r0 then 1 else 0) = 0 then 0
      else if ¬j = 0 then if ¬j = 1 then v4 - v3 else v5 - v3 else r0 - v3)
    (e1 : v1 = v2 * fee / 10^10) (le : v1 ≤ v2)
    (e0 : v0 = (v2 - v1) / if ¬j = 0 then 10^12 else 1) (ok : ¬ v0 < minimum) : ¬ w24 < minimum := by
  core_arith

/-! ### Greatest and least numbers -/

-- a number with the property is at most the greatest one
example (x y a b n m : Nat) (_ : IsMax (fun n => n^2 ≤ x*y) n) (_ : IsMax (fun n => n^2 ≤ (x+a)*(y+b)) m) : n ≤ m := by
  core_arith
example (x y n m : Nat) (_ : x ≤ y) (_ : IsMin (fun n => x ≤ n^2) n) (_ : IsMin (fun n => y ≤ n^2) m) (_ : m < n) :
    False := by core_arith
-- also if a fact says that it has the property
example (x y a b n m t k : Nat) (_ : IsMax (fun n => n^2 ≤ x*y) n) (_ : IsMax (fun n => n^2 ≤ (x+a)*(y+b)) m)
    (_ : n ≤ m) (_ : k = m-n) (_ : t^2 ≤ x*y) : (t+k)^2 ≤ (x+a)*(y+b) := by core_arith
-- one exists if the property holds somewhere and has a bound
example (x y : Nat) : ∃ n, IsMax (fun n => n^2 ≤ x*y) n := by core_arith
example (x y : Nat) (_ : 0 < x) : ∃ n, IsMax (fun n => n*x ≤ y) n := by core_arith
example (p s x : Nat) (_ : 1 < p) : ∃ n, IsMax (fun n => p*n + n^3 ≤ p*s + x + n) n := by core_arith
example (x y : Nat) : ∃ n, IsMin (fun n => x*y ≤ n^2) n := by core_arith
/-- error: core_arith: no proof -/
#guard_msgs (error, substring := true) in
example (x y : Nat) : ∃ n, IsMax (fun n => n*x ≤ y) n := by core_arith
/-- error: core_arith: no proof -/
#guard_msgs (error, substring := true) in
example (x y : Nat) : ∃ n, IsMin (fun n => y ≤ n*x) n := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (x y n m : Nat) (_ : IsMax (fun n => n^2 ≤ x) n) (_ : IsMax (fun n => n^2 ≤ y) m) : n ≤ m := by core_arith

-- The search for a counterexample has to end: no number satisfies the fact about all numbers.
/-- error: core_arith -/
#guard_msgs (error, substring := true) in
example (a v : Nat) (_ : v = 0) (_ : a ≤ 10^30) (_ : ∀ x, ¬ (x^2 ≤ a ∧ ∀ y, y^2 ≤ a → y ≤ x)) : False := by core_arith

/-! A product less one in two words, divided and rounded up. The code tests for a product of zero, and that the
quotient still has room for the one. Without that test the result can be 2^256 (p = r = 2^128, e = 1). -/
example (p r h w l e v u : Nat) (hp : p < modulus) (hr : r < modulus) (he : e < modulus) (e0 : e ≠ 0) (hw : w = p*r % modulus)
    (pos : ¬(p*r/modulus = 0 ∧ ¬(p*r/modulus = 0 ∧ ¬w = 0))) (hl : l = (w + (modulus-1))%modulus)
    (hh : h = (p*r/modulus + modulus - flag (w = 0))%modulus) (hv : v = (h%e*modulus + l)/e)
    (test : (h/e + flag ((v+1)%modulus < v))%modulus = 0)
    (hu : u = if p*r = 0 then 0 else 1 + (p*r-1)/e) : (v+1)%modulus = u ∧ u < modulus := by core_arith
-- One factor is known to be positive, so the test for a product of zero is about the other one. No size is known for the result.
example (p r h w l e v : Nat) (hp : p < modulus) (hr : r < modulus) (he : e < modulus) (e0 : e ≠ 0) (p0 : p ≠ 0) (hw : w = p*r % modulus)
    (pos : ¬(p*r/modulus = 0 ∧ ¬(¬w = 0 ∧ p*r/modulus = 0))) (hl : l = (w + (modulus-1))%modulus)
    (hh : h = (p*r/modulus + modulus - flag (w = 0))%modulus) (hv : v = (h%e*modulus + l)/e) :
    (v+1)%modulus + (h/e + flag ((v+1)%modulus < v))%modulus*modulus = if p*r = 0 then 0 else 1 + (p*r-1)/e := by core_arith
/-- error: core_arith: no proof -/
#guard_msgs (error, substring := true) in
example (p r h w l e v u : Nat) (hp : p < modulus) (hr : r < modulus) (he : e < modulus) (e0 : e ≠ 0) (hw : w = p*r % modulus)
    (pos : ¬(p*r/modulus = 0 ∧ ¬(p*r/modulus = 0 ∧ ¬w = 0))) (hl : l = (w + (modulus-1))%modulus)
    (hh : h = (p*r/modulus + modulus - flag (w = 0))%modulus) (hv : v = (h%e*modulus + l)/e) (test : h/e = 0)
    (hu : u = if p*r = 0 then 0 else 1 + (p*r-1)/e) : u < modulus := by core_arith

/-! ### Greatest and least numbers -/

-- a number with the property is at most the greatest one
example (x y a b n m : Nat) (_ : IsMax (fun n => n^2 ≤ x*y) n) (_ : IsMax (fun n => n^2 ≤ (x+a)*(y+b)) m) : n ≤ m := by
  core_arith
example (x y n m : Nat) (_ : x ≤ y) (_ : IsMin (fun n => x ≤ n^2) n) (_ : IsMin (fun n => y ≤ n^2) m) (_ : m < n) :
    False := by core_arith
-- also if a fact says that it has the property
example (x y a b n m t k : Nat) (_ : IsMax (fun n => n^2 ≤ x*y) n) (_ : IsMax (fun n => n^2 ≤ (x+a)*(y+b)) m)
    (_ : n ≤ m) (_ : k = m-n) (_ : t^2 ≤ x*y) : (t+k)^2 ≤ (x+a)*(y+b) := by core_arith
-- one exists if the property holds somewhere and has a bound
example (x y : Nat) : ∃ n, IsMax (fun n => n^2 ≤ x*y) n := by core_arith
example (x y : Nat) (_ : 0 < x) : ∃ n, IsMax (fun n => n*x ≤ y) n := by core_arith
example (p s x : Nat) (_ : 1 < p) : ∃ n, IsMax (fun n => p*n + n^3 ≤ p*s + x + n) n := by core_arith
example (x y : Nat) : ∃ n, IsMin (fun n => x*y ≤ n^2) n := by core_arith
/-- error: core_arith: no proof -/
#guard_msgs (error, substring := true) in
example (x y : Nat) : ∃ n, IsMax (fun n => n*x ≤ y) n := by core_arith
/-- error: core_arith: no proof -/
#guard_msgs (error, substring := true) in
example (x y : Nat) : ∃ n, IsMin (fun n => y ≤ n*x) n := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (x y n m : Nat) (_ : IsMax (fun n => n^2 ≤ x) n) (_ : IsMax (fun n => n^2 ≤ y) m) : n ≤ m := by core_arith

-- The search for a counterexample has to end: no number satisfies the fact about all numbers.
/-- error: core_arith -/
#guard_msgs (error, substring := true) in
example (a v : Nat) (_ : v = 0) (_ : a ≤ 10^30) (_ : ∀ x, ¬ (x^2 ≤ a ∧ ∀ y, y^2 ≤ a → y ≤ x)) : False := by core_arith

/-! ### A coefficient that is a choice: a value on its way between two others -/

section
variable (now beg fin a b r s q : Nat) (_ : now < 2^64) (_ : a < 10^6) (_ : b < 10^6) (_ : 0 < a) (_ : 0 < b)
  (_ : r ≤ 10^30) (_ : s ≤ 10^18) (_ : q ≤ 10^18)
include now beg fin a b r s q

/-- The code and the statement spell the choice in different ways, and it is the same number. -/
example (d : Nat)
    (_ : 27*(r*(s*(q*((if now < fin then if a < b then a + (now-beg)*(b-a)/(fin-beg) else a - (a-b)*(now-beg)/(fin-beg) else b)*3-1))))*d + d^4 ≤ 81*(r*(s*(q*(if now < fin then if a < b then a + (now-beg)*(b-a)/(fin-beg) else a - (a-b)*(now-beg)/(fin-beg) else b))))*(r+s+q))
    (_ : Math.Top ({ p := [0,27*(r*(s*(q*((if now < fin then if a < b then a + (now-beg)*(b-a)/(fin-beg) else a - (a-b)*(now-beg)/(fin-beg) else b)*3-1)))),0,0,1],c := 81*(r*(s*(q*(if now < fin then if a < b then a + (now-beg)*(b-a)/(fin-beg) else a - (a-b)*(now-beg)/(fin-beg) else b))))*(r+s+q) } : Math.Convex).Below d) :
    Math.IsMax (fun n => n^4 + 3*(if fin ≤ now then b else if b ≤ a then a - (a-b)*(now-beg)/(fin-beg) else a + (b-a)*(now-beg)/(fin-beg))*n*(27*(r*s*q)) ≤ (3*(if fin ≤ now then b else if b ≤ a then a - (a-b)*(now-beg)/(fin-beg) else a + (b-a)*(now-beg)/(fin-beg))*(r+s+q) + n)*(27*(r*s*q))) d := by
  core_arith

/-- The product is a word because the share stays below the way, and only the case of the choice tells that. -/
example (d : Nat)
    (_ : 27*((r*(s*(q*((if now < fin then if a < b then a + (now-beg)*(b-a)/(fin-beg) else a - (a-b)*(now-beg)/(fin-beg) else b)*3-1)))) % 2^256)*d + d^4 ≤ 81*(r*(s*(q*(if now < fin then if a < b then a + (now-beg)*(b-a)/(fin-beg) else a - (a-b)*(now-beg)/(fin-beg) else b))))*(r+s+q))
    (_ : Math.Top ({ p := [0,27*((r*(s*(q*((if now < fin then if a < b then a + (now-beg)*(b-a)/(fin-beg) else a - (a-b)*(now-beg)/(fin-beg) else b)*3-1)))) % 2^256),0,0,1],c := 81*(r*(s*(q*(if now < fin then if a < b then a + (now-beg)*(b-a)/(fin-beg) else a - (a-b)*(now-beg)/(fin-beg) else b))))*(r+s+q) } : Math.Convex).Below d) :
    Math.IsMax (fun n => n^4 + 3*(if fin ≤ now then b else if b ≤ a then a - (a-b)*(now-beg)/(fin-beg) else a + (b-a)*(now-beg)/(fin-beg))*n*(27*(r*s*q)) ≤ (3*(if fin ≤ now then b else if b ≤ a then a - (a-b)*(now-beg)/(fin-beg) else a + (b-a)*(now-beg)/(fin-beg))*(r+s+q) + n)*(27*(r*s*q))) d := by
  core_arith
/-- The statement has a name for the choice, and its unknown stands in one of two places. The place is
known first, the choice stays a number. -/
example (j v d : Nat) (_ : j < 3) (_ : ¬2 = j) (_ : v = if fin ≤ now then b else if b ≤ a then a - (a-b)*(now-beg)/(fin-beg) else a + (b-a)*(now-beg)/(fin-beg)) (_ : 0 < r) (_ : 0 < q)
    (_ : Math.Top ({ p := [0,9*((if now < fin then if a < b then a + (now-beg)*(b-a)/(fin-beg) else a - (a-b)*(now-beg)/(fin-beg) else b)*((if j = 0 then q else r)*s))],c := (if now < fin then if a < b then a + (now-beg)*(b-a)/(fin-beg) else a - (a-b)*(now-beg)/(fin-beg) else b)*s*(r+q) } : Math.Convex).Below d)
    (_ : 9*((if now < fin then if a < b then a + (now-beg)*(b-a)/(fin-beg) else a - (a-b)*(now-beg)/(fin-beg) else b)*((if j = 0 then q else r)*s))*d ≤ (if now < fin then if a < b then a + (now-beg)*(b-a)/(fin-beg) else a - (a-b)*(now-beg)/(fin-beg) else b)*s*(r+q)) :
    Math.IsMax (fun n => 9*v*((if ¬0 = j then r else n)*(if ¬1 = j then q else n))*s ≤ v*(r+q)*s) d := by
  core_arith
end

/-! ### The third word of a sum of two long products -/

/-- The middle words give one carry at most. The statement about that is not asked of a solver: with
these polynomials it does not answer. -/
example (now beg fin a b r s c y : Nat) (_ : now < 2^64) (_ : a < 10^6) (_ : b < 10^6)
    (_ : r < 2^100) (_ : s < 2^100) (_ : c < 2^112) (_ : y < 2^224) :
    let A := if now < fin then if a < b then a + (now-beg)*(b-a)/(fin-beg) else a - (a-b)*(now-beg)/(fin-beg) else b
    let P := 81*(y*(A*s))*(r*(1+c))
    let Q := (1+c)*((1+c)*((1+c)*(1+c)))
    (Hence.EVM.flag ((P+Q)/2^256%2^256 < (P/2^256+Q/2^256)%2^256) ||| (Q/2^256+P/2^256%2^256)/2^256) + P/2^256/2^256 =
      (P+Q)/2^512 := by intro A P Q; subst A P Q; core_arith

/-! ### Several reasons to refuse, collected in one word -/

example (w a b c v : Nat) (_ : v < 2^256) (_ : a < 2^256) (_ : b < 2^256) (_ : c < 2^256) (_ : w = 0)
    (_ : w = ((if 10^10 < c then 1 else 0) ||| (b >>> 160 ||| (v ||| 0)) ||| if 10^6 ≤ a then 1 else 0)) :
    v = 0 ∧ b < 2^160 ∧ a < 10^6 := by refine ⟨?_,?_,?_⟩ <;> core_arith

/-! ### A number less one, in words -/

-- The borrow goes through every word that is zero. All words are those of the one number `a-1`.
example (a lo mid hi : Nat) (_ : 0 < a) (_ : a < modulus*modulus*1000) (_ : lo = a%modulus)
    (_ : mid = a/modulus%modulus) (_ : hi = a/(modulus*modulus)) :
    (hi + modulus - flag (mid < flag (lo = 0)))%modulus = (a-1)/(modulus*modulus) := by core_arith
example (a lo mid : Nat) (_ : 0 < a) (_ : lo = a%modulus) (_ : mid = a/modulus%modulus) :
    (mid + modulus - flag (lo = 0))%modulus = (a-1)/modulus%modulus := by core_arith
example (a : Nat) (_ : 0 < a) : (a%modulus + (modulus-1))%modulus = (a-1)%modulus := by core_arith
-- The parts of one product, with its factors in both orders.
example (p lo hi : Nat) (_ : 0 < p) (_ : p < modulus) (_ : lo = 1000*p%modulus) (_ : hi = p*1000/modulus) :
    (hi + modulus - flag (lo = 0))%modulus = (1000*p-1)/modulus := by core_arith
-- Zero has no number before it.
/-- error: core_arith: the condition is false for a = 0 -/
#guard_msgs (error, substring := true) in
example (a : Nat) : (a%modulus + (modulus-1))%modulus = (a-1)%modulus := by core_arith

/-! ### A remainder by a constant, word by word -/

example (n r2 r1 t1 r0 t0 : Nat) (_ : r2 = n/(modulus*modulus) - 997*(n/(modulus*modulus)/997))
    (_ : t1 = r2*668%997 + n/modulus%modulus%997) (_ : r1 = t1 - 997*flag (997 ≤ t1))
    (_ : t0 = r1*668%997 + n%modulus%997) (_ : r0 = t0 - 997*flag (997 ≤ t0)) : r0 = n%997 := by core_arith
-- `2^256 % 997` is 668
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (n r1 t0 r0 : Nat) (_ : r1 = n/modulus%997) (_ : t0 = r1*669%997 + n%modulus%997)
    (_ : r0 = t0 - 997*flag (997 ≤ t0)) : r0 = n%997 := by core_arith

/-! ### Words of a quotient by an unknown number -/

-- The quotient and one more fit a word if nothing is left above the lowest word.
example (n d q0 q1 q2 : Nat) (_ : 0 < d) (_ : q0 = n/(997*d)%modulus) (_ : q1 = n/(997*d)/modulus%modulus)
    (_ : q2 = n/(997*d)/(modulus*modulus)) (_ : q2 + (q1 + (1+q0)/modulus)/modulus = 0)
    (_ : (q1 + (1+q0)/modulus)%modulus = 0) : 1 + n/(997*d) < modulus := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (n d q0 q1 q2 : Nat) (_ : 0 < d) (_ : q0 = n/(997*d)%modulus) (_ : q1 = n/(997*d)/modulus%modulus)
    (_ : q2 = n/(997*d)/(modulus*modulus)) (_ : q2 + (q1 + (1+q0)/modulus)/modulus = 0) :
    1 + n/(997*d) < modulus := by core_arith

/-! ### A test whose result is a variable -/

-- `ok = 1` says that `a` is not zero, and the operations before it need that.
example (a b ok w : Nat) (_ : a < modulus) (_ : w = (a + modulus - 1)%modulus) (_ : ok = flag (0 < a)) (_ : ok = 1) :
    w = a-1 := by core_arith

/-! ### A product above a number has no factor that is zero -/

example (a b c k : Nat) (_ : k < a*b*c ∨ ¬b = 0) : 0 < b := by core_arith
example (a b c k d : Nat) (_ : ¬a = 0) (_ : ¬b = 0 ∧ ¬c = 0 ∨ k < c*(a*b)) (_ : d = b*c) : 0 < d := by core_arith
-- a number that is no factor says something of its own
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (a b c k : Nat) (_ : k < a*b ∨ ¬c = 0) : 0 < c := by core_arith
-- The code tests both words of a product for zero, and one of its factors is a sum.
example (x y z A : Nat) (_ : x ≤ 10^30) (_ : y ≤ 10^18) (_ : z ≤ 10^18) (_ : A < 10^6)
    (_ : ¬(z*(x*y)*(A*(z*10^12 + (x + y*10^12)))/modulus = 0 ∧
      ¬(z*(x*y)*(A*(z*10^12 + (x + y*10^12)))/modulus = 0 ∧ ¬z*(x*y)*(A*(z*10^12 + (x + y*10^12)))%modulus = 0))) :
    0 < 81*(x*(y*(z*A)))*(x + (10^12*y + 10^12*z)) := by core_arith
-- The sum is positive, its parts need not be.
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (a b c : Nat) (_ : ¬(a*(b+c)/modulus = 0 ∧ ¬(a*(b+c)/modulus = 0 ∧ ¬a*(b+c)%modulus = 0))) : 0 < b := by core_arith

/-! ### The upper part of a quotient that fits its words -/

example (n d : Nat) (hd : 0 < d) (low : 1 + n/d ≤ modulus*modulus-1) :
    n/(modulus*d) % modulus ≤ (1 + n/d)/modulus := by core_arith
-- The top word of a price of three words is zero.
example (n d : Nat) (hd : 0 < d) (low : 1 + n/d ≤ modulus*modulus-1)
    (h : ¬ n/(modulus*modulus*d) + flag ((1 + n/d)/modulus < n/(modulus*d) % modulus) = 0 ∨ 1 + n/d ≤ modulus-1) :
    1 + n/d < modulus := by core_arith
-- With one word more the upper part need not be a word.
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (n d : Nat) (hd : 0 < d) (low : n/d < modulus*modulus*2) : n/(modulus*d) % modulus = n/d/modulus := by core_arith

-- Two equations give a number each, and the second is read with the first one known. No values are at hand for these
-- facts, so what the wrap needs is asked of the facts.
example (a b c x y z u w p q : Nat) (_ : p*p = 2*(q*q)+1) (_ : 10^6 < p) (_ : a + c = b + 7)
    (_ : x + z*w % modulus = y + 5) (_ : b * u ≤ 100) (_ : y * u ≤ 200) : b * u + y * u ≤ 300 := by
  condensed; core_arith
-- The code tests two words for zero and leaves out its first solver. It comes before the second one, like the test
-- of a guess, but nothing else says that one of the numbers is zero.
example (x y z A p q s t u v w k c : Nat) (hx : x ≤ 10^30) (hy : y ≤ 10^18) (hz : z ≤ 10^18) (hA : A ≤ 10^6)
    (h0 : ¬A = 0) (h1 : p < modulus) (h2 : p = x*y%modulus) (h3 : q < modulus) (h4 : q = z*p%modulus)
    (h5 : s < modulus) (h6 : s = (x+(y+z)%modulus)%modulus) (h7 : t < modulus) (h8 : t = A*s%modulus)
    (h9 : u < modulus) (h10 : u = t*q%(modulus-1)) (h11 : v < modulus) (h12 : v = q*t%modulus)
    (h13 : ¬(((u+modulus-v)%modulus+modulus-if u < v then 1 else 0)%modulus = 0 ∧ ¬v = 0))
    (h14 : ((u+modulus-v)%modulus+modulus-if u < v then 1 else 0)%modulus = 0)
    (h15 : w < modulus) (h16 : Math.Top (⟨[0,k,0,0,1],0,c⟩ : Math.Convex).Below w) (h17 : ¬x = 0) (h18 : ¬z = 0) :
    y = 0 := by
  condensed; core_arith

/-! ### A share that rounds up is no more than the amount either -/

example (w S b : Nat) (_ : w ≤ 2^112) (_ : b < S) (_ : S ≤ 2^112) :
    (w*(S-b)+(S-b)-1)/S * ((w*(S-b)+(S-b)-1)/S) < modulus := by core_arith
example (w S b c d : Nat) (_ : w ≤ 2^112) (_ : b < S) (_ : S ≤ 2^112) (_ : c ≤ 2^112) (_ : d ≤ S) :
    (1 + (w*(S-b)-1)/S) * ((c*(2*d)+w*b)/S) < 2^227 := by core_arith

-- The upper word of the product is zero, and then the field above the other one has no bits.
example (x a b c : Nat) (_ : a ≤ 1000) (_ : b ≤ 1000) (_ : x < modulus) :
    x/1024 ||| (a*b/modulus - flag (a*b % modulus < c))*2^246 ≤ x/1024 := by core_arith

/-! ### A proof about a sum mentions the terms of that sum only -/

open Lean Meta Elab Command in
/-- The table of terms is shared, and one of them can belong to a variable that no longer exists. -/
elab "check_terms" : command => liftTermElabM do
  let twice (x : Expr) := mkNatAdd (mkNatMul x (mkNatLit 2)) x
  let table ← withLocalDeclD `z (mkConst ``Nat) fun z => return (← (Mono.expand? (twice z)).run #[]).2
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let (some (_,e,h),_) ← (Mono.expand? (twice n)).run table | throwError "no sum"
    unless (collectFVars {} h).fvarIds == #[n.fvarId!] do throwError "a term of another sum"
    unless ← isDefEq (← inferType h) (mkNatEq (twice n) e) do throwError "another statement"
    check h
check_terms

/-! ### The same condition with its terms in other places -/

-- The specification of a pool states its equation with `x^4` and one sum, and the code compares two products. Behind a
-- rising factor of three cases nothing but the terms themselves decides this cheaply.
example (r0 r1 r2 a0 a1 a2 u w x q t e f a b : Nat) (_ : t < 2^64) (_ : a ≤ 999999) (_ : b ≤ 999999) (_ : ¬a = 0) (_
      : ¬b = 0) (_ : e ≤ t ∨ a < b ∨ f ≤ t) (_ : e ≤ t ∨ a < b ∨ f ≤ e) (_ : w ≤ 5192296858534827628530496329220096)
      (_ : u ≤ 5192296858534827628530496329220096) (_ : x ≤ 5192296858534827628530496329220096)
  (_ : r0 ≤ 10^30) (_ : r1*1000000000000 ≤ 10^30) (_ : r2*1000000000000 ≤ 10^30) (_ : q ≤ 5000000000) (_ : ¬r0 = a0)
      (_ : a0 ≤ r0) (_ : ¬r1 = a1) (_ : a1 ≤ r1) (_ : ¬r2 = a2) (_ : a2 ≤ r2)
  (_ : w*(w*(w*w) + 27000000000000000000000000*((r2-a2)*((r0-a0)*((r1-a1)*((if t < e then if a < b then a +
      (t-f)*(b-a)/(e-f) else a - (a-b)*(t-f)/(e-f) else b)*3-1))))) ≤ 81000000000000000000000000*((if t < e then if a
      < b then a + (t-f)*(b-a)/(e-f) else a - (a-b)*(t-f)/(e-f) else
      b)*((r2-a2)*((r0-a0)*(r1-a1))))*(1000000000000*(r2-a2)+((r0-a0)+1000000000000*(r1-a1))))
  (_ : Math.Top (Math.Convex.mk [0,27000000000000000000000000*((r2-a2)*((r0-a0)*((r1-a1)*((if t < e then if a < b
      then a + (t-f)*(b-a)/(e-f) else a - (a-b)*(t-f)/(e-f) else b)*3-1)))),0,0,1] 0 (81000000000000000000000000*((if
      t < e then if a < b then a + (t-f)*(b-a)/(e-f) else a - (a-b)*(t-f)/(e-f) else
      b)*((r2-a2)*((r0-a0)*(r1-a1))))*(1000000000000*(r2-a2)+((r0-a0)+1000000000000*(r1-a1))))).Below w)
  (_ : ((3*q/8*(if w*r0/(1+u) < (r0-a0) then (r0-a0) - w*r0/(1+u) else w*r0/(1+u) - (r0-a0)))/10000000000) < (r0-a0))
  (_ : ((3*q/8*(if w*r1/(1+u) < (r1-a1) then (r1-a1) - w*r1/(1+u) else w*r1/(1+u) - (r1-a1)))/10000000000) < (r1-a1))
  (_ : ((3*q/8*(if w*r2/(1+u) < (r2-a2) then (r2-a2) - w*r2/(1+u) else w*r2/(1+u) - (r2-a2)))/10000000000) < (r2-a2))
  (v : Nat) (_ : v = (if e ≤ t then b else if b ≤ a then a - (a-b)*(t-f)/(e-f) else a + (b-a)*(t-f)/(e-f))) (v0 :
      Nat) (_ : v0 = (r0-a0)) (_ : ¬v0 = 0) (v1 : Nat) (_ : v1 = (r1-a1)) (_ : ¬v1 = 0) (v2 : Nat) (_ : v2 = (r2-a2))
      (_ : ¬v2 = 0) : Math.IsMax (fun n => n^4 + 3*v*n*(27*(v0*(v1*1000000000000)*(v2*1000000000000))) ≤
      (3*v*(v0+v1*1000000000000+v2*1000000000000)+n)*(27*(v0*(v1*1000000000000)*(v2*1000000000000)))) w := by
      core_arith

-- The same after fees. The facts and the goal write the fee with its factors in another order, inside of a quotient,
-- and the goal says as well that no difference is below zero.
set_option maxHeartbeats 20000 in
example (r0 r1 r2 a0 a1 a2 u w x q t e f a b : Nat) (_ : t < 2^64) (_ : a ≤ 999999) (_ : b ≤ 999999) (_ : ¬a = 0) (_ :
    ¬b = 0) (_ : e ≤ t ∨ a < b ∨ f ≤ t) (_ : e ≤ t ∨ a < b ∨ f ≤ e) (_ : w ≤ 5192296858534827628530496329220096) (_ :
    u ≤ 5192296858534827628530496329220096) (_ : x ≤ 5192296858534827628530496329220096)
  (_ : r0 ≤ 10^30) (_ : r1*1000000000000 ≤ 10^30) (_ : r2*1000000000000 ≤ 10^30) (_ : q ≤ 5000000000) (_ : ¬r0 = a0)
      (_ : a0 ≤ r0) (_ : ¬r1 = a1) (_ : a1 ≤ r1) (_ : ¬r2 = a2) (_ : a2 ≤ r2)
  (_ : ((3*q/8*(if w*r0/(1+u) < (r0-a0) then (r0-a0) - w*r0/(1+u) else w*r0/(1+u) - (r0-a0)))/10000000000) <
      (r0-a0))
  (_ : ((3*q/8*(if w*r1/(1+u) < (r1-a1) then (r1-a1) - w*r1/(1+u) else w*r1/(1+u) - (r1-a1)))/10000000000) <
      (r1-a1))
  (_ : ((3*q/8*(if w*r2/(1+u) < (r2-a2) then (r2-a2) - w*r2/(1+u) else w*r2/(1+u) - (r2-a2)))/10000000000) <
      (r2-a2))
  (_ : x*(x*(x*x) + 27000000000000000000000000*(((r2-a2) - ((3*q/8*(if w*r2/(1+u) < (r2-a2) then (r2-a2) -
      w*r2/(1+u) else w*r2/(1+u) - (r2-a2)))/10000000000))*(((r0-a0) - ((3*q/8*(if w*r0/(1+u) < (r0-a0) then (r0-a0)
      - w*r0/(1+u) else w*r0/(1+u) - (r0-a0)))/10000000000))*(((r1-a1) - ((3*q/8*(if w*r1/(1+u) < (r1-a1) then
      (r1-a1) - w*r1/(1+u) else w*r1/(1+u) - (r1-a1)))/10000000000))*((if t < e then if a < b then a +
      (t-f)*(b-a)/(e-f) else a - (a-b)*(t-f)/(e-f) else b)*3-1))))) ≤ 81000000000000000000000000*((if t < e then if
      a < b then a + (t-f)*(b-a)/(e-f) else a - (a-b)*(t-f)/(e-f) else b)*(((r2-a2) - ((3*q/8*(if w*r2/(1+u) <
      (r2-a2) then (r2-a2) - w*r2/(1+u) else w*r2/(1+u) - (r2-a2)))/10000000000))*(((r0-a0) - ((3*q/8*(if w*r0/(1+u)
      < (r0-a0) then (r0-a0) - w*r0/(1+u) else w*r0/(1+u) - (r0-a0)))/10000000000))*((r1-a1) - ((3*q/8*(if
      w*r1/(1+u) < (r1-a1) then (r1-a1) - w*r1/(1+u) else w*r1/(1+u) -
      (r1-a1)))/10000000000)))))*(1000000000000*((r2-a2) - ((3*q/8*(if w*r2/(1+u) < (r2-a2) then (r2-a2) -
      w*r2/(1+u) else w*r2/(1+u) - (r2-a2)))/10000000000))+(((r0-a0) - ((3*q/8*(if w*r0/(1+u) < (r0-a0) then (r0-a0)
      - w*r0/(1+u) else w*r0/(1+u) - (r0-a0)))/10000000000))+1000000000000*((r1-a1) - ((3*q/8*(if w*r1/(1+u) <
      (r1-a1) then (r1-a1) - w*r1/(1+u) else w*r1/(1+u) - (r1-a1)))/10000000000)))))
  (_ : Math.Top (Math.Convex.mk [0,27000000000000000000000000*(((r2-a2) - ((3*q/8*(if w*r2/(1+u) < (r2-a2) then
      (r2-a2) - w*r2/(1+u) else w*r2/(1+u) - (r2-a2)))/10000000000))*(((r0-a0) - ((3*q/8*(if w*r0/(1+u) < (r0-a0)
      then (r0-a0) - w*r0/(1+u) else w*r0/(1+u) - (r0-a0)))/10000000000))*(((r1-a1) - ((3*q/8*(if w*r1/(1+u) <
      (r1-a1) then (r1-a1) - w*r1/(1+u) else w*r1/(1+u) - (r1-a1)))/10000000000))*((if t < e then if a < b then a +
      (t-f)*(b-a)/(e-f) else a - (a-b)*(t-f)/(e-f) else b)*3-1)))),0,0,1] 0 (81000000000000000000000000*((if t < e
      then if a < b then a + (t-f)*(b-a)/(e-f) else a - (a-b)*(t-f)/(e-f) else b)*(((r2-a2) - ((3*q/8*(if w*r2/(1+u)
      < (r2-a2) then (r2-a2) - w*r2/(1+u) else w*r2/(1+u) - (r2-a2)))/10000000000))*(((r0-a0) - ((3*q/8*(if
      w*r0/(1+u) < (r0-a0) then (r0-a0) - w*r0/(1+u) else w*r0/(1+u) - (r0-a0)))/10000000000))*((r1-a1) -
      ((3*q/8*(if w*r1/(1+u) < (r1-a1) then (r1-a1) - w*r1/(1+u) else w*r1/(1+u) -
      (r1-a1)))/10000000000)))))*(1000000000000*((r2-a2) - ((3*q/8*(if w*r2/(1+u) < (r2-a2) then (r2-a2) -
      w*r2/(1+u) else w*r2/(1+u) - (r2-a2)))/10000000000))+(((r0-a0) - ((3*q/8*(if w*r0/(1+u) < (r0-a0) then (r0-a0)
      - w*r0/(1+u) else w*r0/(1+u) - (r0-a0)))/10000000000))+1000000000000*((r1-a1) - ((3*q/8*(if w*r1/(1+u) <
      (r1-a1) then (r1-a1) - w*r1/(1+u) else w*r1/(1+u) - (r1-a1)))/10000000000)))))).Below x)
  (v : Nat) (_ : v = (if e ≤ t then b else if b ≤ a then a - (a-b)*(t-f)/(e-f) else a + (b-a)*(t-f)/(e-f))) (v0 :
      Nat) (_ : v0 = (r0-a0)) (_ : ¬v0 = 0) (v1 : Nat) (_ : v1 = (r1-a1)) (_ : ¬v1 = 0) (v2 : Nat) (_ : v2 =
      (r2-a2)) (_ : ¬v2 = 0)  (f0 : Nat) (_ : f0 = (if v0 ≤ r0*w/(u+1) then r0*w/(u+1) - v0 else v0 -
      r0*w/(u+1))*(q*3/8)/10000000000) (_ : ¬v0 ≤ f0) (f1 : Nat) (_ : f1 = (if v1 ≤ r1*w/(u+1) then r1*w/(u+1) - v1
      else v1 - r1*w/(u+1))*(q*3/8)/10000000000) (_ : ¬v1 ≤ f1) (f2 : Nat) (_ : f2 = (if v2 ≤ r2*w/(u+1) then
      r2*w/(u+1) - v2 else v2 - r2*w/(u+1))*(q*3/8)/10000000000) (_ : ¬v2 ≤ f2)  :
    Math.IsMax (fun n => ((f0 ≤ v0 ∧ f1 ≤ v1) ∧ f2 ≤ v2) ∧ n^4 +
        3*v*n*(27*((v0-f0)*((v1-f1)*1000000000000)*((v2-f2)*1000000000000))) ≤
        (3*v*(v0-f0+(v1-f1)*1000000000000+(v2-f2)*1000000000000)+n)*(27*((v0-f0)*((v1-f1)*1000000000000)*((v2-f2)*1000000000000))))
        x := by core_arith

/-! ### An unknown with one value left -/

example (r : Nat → Nat) (j : Nat) (hj : j < 3) (a : ¬j = 0) (b : ¬j = 1) (h : r 2 ≤ 7) : r j ≤ 7 := by core_arith
example (r : Nat → Nat) (j : Nat) (a : ¬j = 4) (b : ¬j = 6) (c : ¬j = 5) (hj : j < 7) (l : 3 < j+1) (h : r 3 ≤ 7) : r j ≤ 7 := by
  core_arith
-- What is taken from an entry of a table and given to two others in whole units, for a coin with its own unit.
example (r : Nat → Nat) (j y fee share x1 x2 G C p a : Nat) (hj : j < 3) (h1 : x1 = r 1*1000000000000) (h2 : x2 = r 2*1000000000000)
    (hG : G = if (if ¬j = 0 then if ¬j = 1 then x2 else x1 else r 0) ≤ y then 0 else (if ¬j = 0 then if ¬j = 1 then x2 else x1 else r 0) - y)
    (hC : C = G*fee/10000000000) (h : C ≤ G) (hp : p = (G-C)/(if ¬j = 0 then 1000000000000 else 1))
    (ha : a = C*share/10000000000/(if ¬j = 0 then 1000000000000 else 1)) (hs : share ≤ 10000000000) : p + a ≤ r j := by core_arith
/-- error: core_arith: -/
#guard_msgs (error, substring := true) in
example (r : Nat → Nat) (j : Nat) (hj : j < 4) (a : ¬j = 0) (b : ¬j = 1) (h : r 2 ≤ 7) : r j ≤ 7 := by core_arith

/-! ### Polynomials term by term -/

example (a b D : Nat) (ha : ¬a = 0) (hb : ¬b = 0) : D^4 ≤ 27*(a*b*D^5) := by core_arith
-- At `D^4` the balance is large enough for the level `D`.
example (A D a b : Nat) (ha : ¬a = 0) (hb : ¬b = 0) (hA : ¬A = 0) :
    D^4 + 3*A*D*(27*(a*b*D^4)) ≤ (3*A*(a+b+D^4)+D)*(27*(a*b*D^4)) := by core_arith
example (A D a b : Nat) (ha : ¬a = 0) (hb : ¬b = 0) (hA : ¬A = 0) :
    ∃ n, IsMin (fun n => D^4 + 3*A*D*(27*(a*b*n)) ≤ (3*A*(a+b+n)+D)*(27*(a*b*n))) n := by core_arith
-- Without `b > 0` the right side can be zero.
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (a b D : Nat) (ha : ¬a = 0) : D^4 ≤ 27*(a*b*D^5) := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (a D : Nat) (ha : ¬a = 0) : 3*(a*D) + 1 ≤ 3*(a*D^2) := by core_arith
/-! ### A remainder that leaves the number as it is -/

-- A share of `w`, rounded up. Its bound needs the products behind it, not only the sizes of the numbers.
example (a b w : Nat) (_ : a < modulus) (_ : b < a) (_ : w ≤ 2^112) :
    (1 + (w*(a-b) + (a-b) - 1)/a) % modulus = (w*(a-b) + (a-b) - 1)/a + 1 := by core_arith
example (a d w : Nat) (_ : a < modulus) (_ : d ≤ a) (_ : w ≤ 2^112) :
    ((w+1)*d - 1)/a + 1 = (1 + ((w+1)*d - 1)/a) % modulus := by core_arith
-- It does not matter on which side of the sum the number stands.
example (a d w : Nat) (_ : a < modulus) (_ : d ≤ a) (_ : w ≤ 2^112) : 1 + (w*d + d - 1)/a ≤ 2^113 := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (a d w : Nat) (_ : a < modulus) (_ : d ≤ a) (_ : w < modulus) :
    (1 + ((w+1)*d - 1)/a) % modulus = ((w+1)*d - 1)/a + 1 := by core_arith
-- The unknown stands for one coin of several, and a choice says for which.
example (A D a b j : Nat) (_ : ¬a = 0) (_ : ¬b = 0) (_ : j < 2) :
    ∃ n, IsMin (fun n => D^4 + 3*A*D*(27*((if j = 0 then n else a)*(if j = 1 then n else b))) ≤
      (3*A*((if j = 0 then n else a)+(if j = 1 then n else b))+D)*(27*((if j = 0 then n else a)*(if j = 1 then n else b)))) n := by
  core_arith
-- With another balance of zero no balance keeps the level.
/-- error: core_arith -/
#guard_msgs (error, substring := true) in
example (A D a b : Nat) (_ : 0 < D) (_ : ¬a = 0) :
    ∃ n, IsMin (fun n => D^4 + 3*A*D*(27*(a*b*n)) ≤ (3*A*(a+b+n)+D)*(27*(a*b*n))) n := by core_arith
-- One term on the right does not cover two on the left.
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (x y a : Nat) (_ : 0 < x) (_ : 0 < y) (_ : 0 < a) : a*x^2 + a*x*y ≤ a*x^2*y := by core_arith

/-! ### Roots of powers in normal form -/

example (r a b : Nat) (_ : r*(r*r) ≤ a) (_ : a < modulus) (_ : b < 10) (_ : r < modulus) : r + b < modulus := by core_arith
example (r a b : Nat) (_ : r*(r*(r*(r*r))) ≤ a) (_ : a < modulus) (_ : b < 10) (_ : r < modulus) : r + b < modulus := by core_arith
example (z y a : Nat) (_ : z^3 ≤ a) (_ : a < (y+1)^3) : z ≤ y := by core_arith
example (r a b : Nat) (_ : 5*r^3 + a ≤ b) (_ : b < 1000) : r ≤ 5 := by core_arith
/-- error: core_arith: the condition is false for r = 5 -/
#guard_msgs (error, substring := true) in
example (r a b : Nat) (_ : 5*r^3 + a ≤ b) (_ : b < 1000) : r ≤ 4 := by core_arith

/-! ### The start of a search with coefficients from joined paths

The amplification and both balances are what paths have left where they meet. The search only needs the
sizes of these numbers. With their cases, every product of the coefficients is taken apart again. -/

section
variable (a b t e i j k x y z D A u v w r p q m c : Nat)
  (_ : 1 ≤ a) (_ : a < 10^6) (_ : 1 ≤ b) (_ : b < 10^6) (_ : 1 ≤ x) (_ : x ≤ 10^15) (_ : 1 ≤ y) (_ : y ≤ 10^15)
  (_ : 1 ≤ z) (_ : z ≤ 10^15) (_ : 1 ≤ D) (_ : D ≤ 2^56)
  (_ : A = if t < e then if a < b then a + (b-a)*(t/2)/(t+1) else a - (a-b)*(t/2)/(t+1) else b)
  (_ : u = if j = 0 then if i = 1 then x + k else x else if i = 0 then z + k else z)
  (_ : v = if j = 0 then if i = 2 then y + k else y else if j = 1 then if i = 2 then y + k else y else if i = 1 then x + k else x)
  (_ : w = u*v % modulus) (_ : w < modulus) (_ : r = A*w % modulus) (_ : r < modulus)
  (_ : p = 27*((3*A % modulus*((u+v) % modulus) % modulus + D) % modulus) % modulus*w % modulus) (_ : p < modulus)
  (_ : q = 81*r % modulus) (_ : q < modulus) (_ : m = q*D % modulus) (_ : m < modulus)
  (_ : c = D*D % modulus*(D*D % modulus) % modulus) (_ : c < modulus)
include a b t e i j k x y z D A u v w r p q m c

set_option maxHeartbeats 80000 in
example (_ : u ≤ 10^15) (_ : v ≤ 10^15) : Math.Octave.Inv (Math.Convex.Below ⟨[1,p,q],m,c⟩) 225 0 225 := by core_arith
-- The end of the search is too near.
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (_ : u ≤ 10^15) (_ : v ≤ 10^15) : Math.Octave.Inv (Math.Convex.Below ⟨[1,p,q],m,c⟩) 1 0 1 := by core_arith
end

-- Balances less a fee can be zero for all that is said about them, only the later test of the product
-- excludes it. `D` can be one more than the number that bounds `d`.
section
variable (a b t e i j k x y z d s h A D u v w r p q m c f : Nat)
  (_ : 1 ≤ a) (_ : a < 10^6) (_ : 1 ≤ b) (_ : b < 10^6) (_ : x ≤ 10^15) (_ : y ≤ 10^15) (_ : z ≤ 10^15) (_ : f < 10^4)
  (_ : d ≤ 2^56) (_ : h < s) (_ : s < modulus)
  (_ : D = if (1+d)*(s-h) ≤ 0 then 0 else ((1+d)*(s-h)-1)/s+1)
  (_ : A = if t < e then if a < b then a + (b-a)*(t/2)/(t+1) else a - (a-b)*(t/2)/(t+1) else b)
  (_ : u = if i = 0 then x - (if y < x then x-y else y-x)*f/10^10 else z - (if y < z then z-y else y-z)*f/10^10)
  (_ : v = if i = 0 then y - (if z < y then y-z else z-y)*f/10^10 else if i = 1 then y - (if z < y then y-z else z-y)*f/10^10 else x - (if y < x then x-y else y-x)*f/10^10)
  (_ : w = u*v % modulus) (_ : w < modulus) (_ : r = A*w % modulus) (_ : r < modulus)
  (_ : p = 27*((3*A % modulus*((u+v) % modulus) % modulus + D) % modulus) % modulus*w % modulus) (_ : p < modulus)
  (_ : q = 81*r % modulus) (_ : q < modulus) (_ : m = q*D % modulus) (_ : m < modulus)
  (_ : c = D*D % modulus*(D*D % modulus) % modulus) (_ : c < modulus)
include a b t e i j k x y z d s h A D u v w r p q m c f
set_option maxHeartbeats 20000 in
example (_ : ¬q = 0) : Math.Octave.Inv (Math.Convex.Below ⟨[1,p,q],m,c⟩) 225 0 225 := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example : Math.Octave.Inv (Math.Convex.Below ⟨[1,p,q],m,c⟩) 225 0 225 := by core_arith
end

/-! ### A word added to a quotient under a remainder

The search was never the problem: the kernel did not see that `q+0` is `q` for a quotient `q` whose dividend
has a multiple of `2^256`, and unfolded the division instead. -/

set_option maxHeartbeats 20000 in
example (x y z f : Nat) :
    ((y+z*modulus-x)*f/modulus + modulus) % modulus = (y+z*modulus-x)*f/modulus % modulus := by core_arith
set_option maxHeartbeats 20000 in
example (x y z f : Nat) :
    (modulus + (y+z*modulus-x)*f/modulus) % modulus = (y+z*modulus-x)*f/modulus % modulus := by core_arith

/-! ### Sample values for the facts of a goal -/

open Lean Meta Elab Tactic Hence.Core.Tactic in
/-- The search finds values for the facts, and each of them satisfies every fact. -/
elab "has_values" : tactic => withMainContext do
  let facts ← (← getLCtx).foldlM (init := #[]) fun out d => do
    if !d.isImplementationDetail && (← isProp d.type) then return out.push d.type else return out
  let (p,models) ← Refute.samples (← Refute.setup facts (mkConst ``False))
  if models.isEmpty then throwError "no values"
  for h in facts do
    let (c,_) ← (Refute.prop h [] 60).run {atoms := p.atoms}
    unless models.all (c.run ·) do throwError "values that do not satisfy {h}"
  (← getMainGoal).assign (mkConst ``True.intro)

-- A round of a solver. The last result is above the solution, otherwise no round would follow.
example (m x : Nat) (_ : Math.Top (fun z => z*z ≤ m) x) (_ : 0 < m) (_ : (x+m/x)/2 < x) : True := by has_values
example (m x y : Nat) (_ : Math.Top (fun z => z*z ≤ m) x) (_ : 0 < m) (_ : m < modulus) (_ : y = (x+m/x)/2)
    (_ : y < modulus) (_ : ¬(x-y ≤ 1)) : True := by has_values
-- The words of a number that the code computes as a whole follow from it, also if there are three of them.
example (x y z u v w : Nat) (_ : x < modulus) (_ : y < modulus) (_ : z < modulus) (_ : 2^200 < x) (_ : 2^200 < y) (_ : 2^200 < z)
    (_ : u < modulus) (_ : v < modulus) (_ : w < modulus)
    (_ : u + v * modulus +
      w * 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096 =
        x * y * z) : True := by has_values
-- One number that is written in two parts.
example (x y z n : Nat) (_ : x < modulus) (_ : y < modulus) (_ : z < modulus) (_ : 2^200 < x) (_ : 2^200 < y)
    (_ : n % modulus + n / modulus * modulus = if x * y < z then z - x * y else x * y - z) : True := by has_values
-- The loop of a long division. What is left follows from the quotient so far.
example (x y b q r : Nat) (_ : x < modulus) (_ : y < modulus) (_ : 2^200 < x) (_ : 2^200 < y) (_ : 2^100 < b) (_ : b < modulus)
    (_ : Math.Division.Inv (x * y) b q (r % modulus + r / modulus * modulus)) (_ : 0 < q) (_ : b < r) : True := by has_values
-- A solver that has finished.
example (m x : Nat) (_ : Math.Top (fun z => z*z ≤ m) x) (_ : 0 < m) (_ : x ≤ (x+m/x)/2) : True := by has_values
/-- error: no values -/
#guard_msgs in
example (m x : Nat) (_ : Math.Top (fun z => z*z ≤ m) x) (_ : 100 ≤ m) (_ : x < 10) : True := by has_values
-- Numbers from a table, with conditions only about the words that are computed from them.
example (r : List Nat → Nat) (a b c d e f g h : Nat) (_ : a = r [0]*10^12) (_ : b = r [1]*10^12) (_ : c = r [2]*10^12)
    (_ : d = r [3]*10^12) (_ : e = r [4]*10^12) (_ : f = r [5]*10^12) (_ : g = r [6]*10^12) (_ : h = r [7]*10^12)
    (_ : 10^18 ≤ a) (_ : 10^18 ≤ b) (_ : 10^18 ≤ c) (_ : 10^18 ≤ d) (_ : 10^18 ≤ e) (_ : 10^18 ≤ f) (_ : 10^18 ≤ g)
    (_ : 10^18 ≤ h) (_ : a < 10^19) (_ : b < 10^19) (_ : c < 10^19) (_ : d < 10^19) (_ : e < 10^19) (_ : f < 10^19) :
    True := by has_values


/-! ### The solver sees expanded facts before anything is proved about them -/

open Lean Meta Elab Tactic Hence.Core.Tactic in
/-- Every fact gets the same form with and without a proof. -/
elab "same_forms" : tactic => withMainContext do
  let facts ← (← getLCtx).foldlM (init := #[]) fun out d => do
    if !d.isImplementationDetail && (← isProp d.type) then return out.push d.type else return out
  for apart in [false,true] do
    let mut as := #[]
    for h in facts do
      let (e,as') ← (canonicalForm h apart).run as
      let ref ← IO.mkRef {atoms := as : State}
      let r ← (canonical h apart : M Simp.Result) ref
      unless r.expr == e do throwError "{e}\nis not\n{r.expr}"
      unless as' == (← ref.get).atoms do throwError "other unknowns for {h}"
      as := as'
  (← getMainGoal).assign (mkConst ``True.intro)

open Lean Meta Elab Tactic Hence.Core.Tactic in
/-- Values exist that satisfy all facts, so that no contradiction has to be looked for. -/
elab "can_hold" : tactic => withMainContext do
  let facts ← (← getLCtx).foldlM (init := #[]) fun out d => do
    if !d.isImplementationDetail && (← isProp d.type) then return out.push d.type else return out
  unless ← satisfied facts do throwError "no values"
  (← getMainGoal).assign (mkConst ``True.intro)

example (a b c d : Nat) (_ : (a+b)*(c+2)*(a+1) ≤ 7) (_ : (a+b)^3 = c*(b+a)) (_ : a*(b*(d+c))%(b*a) < (c+1)*(1+c)/(a*b+b*a))
    (_ : ¬(a*(b-c)*d = 3 ∧ 2*(c*(d-1)) ≤ a)) (_ : 5 ≤ a^20+a*3+3*a) (_ : (if a*(b+1) = c then (a+1)*b else b*b*2) ≤ d)
    (_ : a+1 ≤ b → (b+1)*c ≤ c*b+c) : True := by same_forms
example (a b : Nat) (_ : 2 ≤ a) (_ : a ≤ b) (_ : b/3 = 4) : True := by can_hold
/-- error: no values -/
#guard_msgs in
example (a b : Nat) (_ : 15 ≤ a) (_ : a ≤ b) (_ : b/3 = 4) : True := by can_hold

/-! ### Terms in normal form are remembered until a fact can change them -/

open Lean Meta Elab Tactic in
/-- Reads a term before every fact of the context and after the last one. Returns what it reads in the end,
and whether the form before the last fact was still remembered after it. -/
def readings (t : Term) : TacticM (Expr × Bool) := withMainContext do
  let t ← instantiateMVars (← elabTermEnsuringType t (some (mkConst ``Nat)))
  let run : Hence.Core.Tactic.M (Expr × Bool) := do
    let mut g := (← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)).mvarId!
    let mut still := false
    for d in ← getLCtx do
      if d.isImplementationDetail || !(← isProp d.type) then continue
      let r : Simp.Result ← g.withContext <| Hence.Core.Tactic.normalize t
      let some g' ← Hence.Core.Tactic.learn g d.type d.toExpr | throwError "a contradiction"
      still := (← get).normal.contains r.expr
      g := g'
    let r : Simp.Result ← g.withContext <| Hence.Core.Tactic.normalize t
    return (r.expr,still)
  run.run' {}

open Lean Meta Elab Tactic in
elab "reads " t:term " as " r:term : tactic => withMainContext do
  let (e,_) ← readings t
  let r ← instantiateMVars (← elabTermEnsuringType r (some (mkConst ``Nat)))
  unless ← withReducible <| isDefEq e r do throwError "it reads {e}"
open Lean Elab Tactic in
elab "keeps " t:term : tactic => do unless (← readings t).2 do throwError "forgotten"

-- Packed balances can leave two debits under the same wrap. Both must fit the cap.
example (x y : Nat) (_ : x + y ≤ 80) : True := by
  reads (336 - x - y) % 256 as 80 - (x + y)
  trivial
example (x y : Nat) (_ : x ≤ 80) (_ : y ≤ 80) : True := by
  reads (336 - x - y) % 256 as (336 - x - y) % 256
  trivial
example (x y : Nat) (_ : (x + y)*10^12 ≤ 10^30) : True := by
  reads (10^18 + modulus - y - x) % modulus as 10^18 - (y + x)
  trivial

-- A bound, the value of an unknown, and the value of an unknown inside a value change a term.
example (x : Nat) (_ : x < 10) : True := by reads (x+3)%modulus as x+3; trivial
example (x y v : Nat) (_ : v = x*y) : True := by reads v+1 as x*y+1; trivial
example (x y u v : Nat) (_ : u = v+1) (_ : v = x*y) : True := by reads u+1 as x*y+2; trivial
-- The value of a new variable and a fact that is known already do not.
example (x y v : Nat) (_ : x < 10) (_ : v = x*y) : True := by keeps (x*y)%modulus; trivial
example (x y : Nat) (_ : x < 10) (_ : x < 20) : True := by keeps (x*y)%modulus; trivial
/-- error: forgotten -/
#guard_msgs in
example (x y : Nat) (_ : x < 10) (_ : y < 20) : True := by keeps (x*y)%modulus; trivial

/-! ### Optima of polynomials with one fact, and with choices that the unknown does not touch -/

-- The greatest level of a pool exists: a level is bounded by one fact on top of the comparison.
example (A a b c : Nat) (hA : 0 < A) :
    ∃ n, IsMax (fun z => z^4 + 3*A*z*(27*(a*b*c)) ≤ (3*A*(a+b+c)+z)*(27*(a*b*c))) n := by core_arith
example (A a b c z : Nat) (hA : 0 < A) (h : z^4 + 3*A*z*(27*(a*b*c)) ≤ (3*A*(a+b+c)+z)*(27*(a*b*c))) :
    z ≤ 3*A*(a+b+c)*(27*(a*b*c)) := by core_arith
-- The amplification moves between two moments. The question only needs that it is positive.
example (r : Nat → Nat) (now a b s e A D i j m x1 x2 : Nat) (ha : 0 < a) (hb : 0 < b)
    (h0 : now < e → s ≤ now) (h1 : now < e → s ≤ e)
    (hA : A = if e ≤ now then b else if b ≤ a then a - (a-b)*(now-s)/(e-s) else a + (b-a)*(now-s)/(e-s))
    (hx1 : x1 = r 1*1000000000000) (hx2 : x2 = r 2*1000000000000) (hi : i < 3) (hj : j < 3) (ij : ¬i = j)
    (p0 : ¬r 0 = 0) (p1 : ¬x1 = 0) (p2 : ¬x2 = 0)
    (hD : IsMin (fun n => (3*A*(r 0+x1+x2)+n)*(27*(r 0*x1*x2)) ≤ n^4 + 3*A*n*(27*(r 0*x1*x2))) D) :
    ∃ n, IsMin (fun n => D^4 + 3*A*D*(27*((if ¬0 = j then if ¬0 = i then r 0 else r 0+m else n)*(if ¬1 = j then if ¬1 = i then x1 else x1+m*1000000000000 else n)*
      (if ¬2 = j then if ¬2 = i then x2 else x2+m*1000000000000 else n))) ≤
      (3*A*((if ¬0 = j then if ¬0 = i then r 0 else r 0+m else n)+(if ¬1 = j then if ¬1 = i then x1 else x1+m*1000000000000 else n)+
      (if ¬2 = j then if ¬2 = i then x2 else x2+m*1000000000000 else n))+D)*(27*((if ¬0 = j then if ¬0 = i then r 0 else r 0+m else n)*(if ¬1 = j then if ¬1 = i then x1 else x1+m*1000000000000 else n)*
      (if ¬2 = j then if ¬2 = i then x2 else x2+m*1000000000000 else n)))) n := by core_arith
-- Without a positive amplification a level need not exist: every number would do.
/-- error: core_arith: no proof -/
#guard_msgs (error, substring := true) in
example (A a b c : Nat) : ∃ n, IsMax (fun z => 3*A*z*(27*(a*b*c)) ≤ (3*A*(a+b+c)+z)*(27*(a*b*c))) n := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (A a z : Nat) (h : z^4 + A*z*a ≤ 5*A*a + z*a) : z ≤ 5*A*a := by core_arith

/-! ### Optima of one polynomial in other numbers -/

-- A pool with less in it has no higher level, whichever way the two are rounded.
example (A x y z a b c B D : Nat) (_ : 0 < A) (_ : a ≤ x) (_ : b ≤ y) (_ : c ≤ z)
    (_ : IsMin (fun n => (3*A*(x+y+z)+n)*(27*(x*y*z)) ≤ n^4 + 3*A*n*(27*(x*y*z))) B)
    (_ : IsMax (fun n => n^4 + 3*A*n*(27*(a*b*c)) ≤ (3*A*(a+b+c)+n)*(27*(a*b*c))) D) : D ≤ B := by core_arith
example (A x y a b B D : Nat) (_ : 0 < A) (_ : a ≤ x) (_ : b ≤ y)
    (_ : IsMin (fun n => (4*A*(x+y)+n)*(4*(x*y)) ≤ n^3 + 4*A*n*(4*(x*y))) B)
    (_ : IsMin (fun n => (4*A*(a+b)+n)*(4*(a*b)) ≤ n^3 + 4*A*n*(4*(a*b))) D) : D ≤ B := by core_arith
-- One balance is not compared, and the order is not strict.
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (A x y z a b c B D : Nat) (_ : 0 < A) (_ : a ≤ x) (_ : b ≤ y)
    (_ : IsMin (fun n => (3*A*(x+y+z)+n)*(27*(x*y*z)) ≤ n^4 + 3*A*n*(27*(x*y*z))) B)
    (_ : IsMax (fun n => n^4 + 3*A*n*(27*(a*b*c)) ≤ (3*A*(a+b+c)+n)*(27*(a*b*c))) D) : D ≤ B := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (A x y z a b c B D : Nat) (_ : 0 < A) (_ : a ≤ x) (_ : b ≤ y) (_ : c ≤ z)
    (_ : IsMin (fun n => (3*A*(x+y+z)+n)*(27*(x*y*z)) ≤ n^4 + 3*A*n*(27*(x*y*z))) B)
    (_ : IsMax (fun n => n^4 + 3*A*n*(27*(a*b*c)) ≤ (3*A*(a+b+c)+n)*(27*(a*b*c))) D) : D < B := by core_arith

/-! ### Conditions beside an optimum, and numbers that are zero together -/

example (A S0 S1 f g : Nat) (_ : 0 < A) (_ : f < S0) (_ : g ≤ S1) :
    ∃ n, IsMax (fun n => (f ≤ S0 ∧ g ≤ S1) ∧ n^3 + 4*A*n*(4*((S0-f)*(S1-g))) ≤ (4*A*((S0-f)+(S1-g))+n)*(4*((S0-f)*(S1-g)))) n := by core_arith
example (s a b : Nat) (_ : 0 < b) (_ : a ≤ b) : ∃ n, IsMin (fun n => a ≤ b ∧ s*(b-a) ≤ n*b) n := by core_arith
-- Nothing says that the condition beside it holds.
/-- error: core_arith: no proof -/
#guard_msgs (error, substring := true) in
example (s a b : Nat) (_ : 0 < b) : ∃ n, IsMin (fun n => a ≤ b ∧ s*(b-a) ≤ n*b) n := by core_arith
-- A level other than zero needs every balance.
example (A x y z b : Nat) (_ : ¬b = 0)
    (_ : IsMin (fun n => (3*A*(x+y+z)+n)*(27*(x*y*z)) ≤ n^4 + 3*A*n*(27*(x*y*z))) b) : 0 < y := by core_arith
example (A x y z s u B C : Nat) (_ : y = 0) (_ : u < s)
    (_ : IsMin (fun n => (3*A*(x+y+z)+n)*(27*(x*y*z)) ≤ n^4 + 3*A*n*(27*(x*y*z))) B)
    (_ : IsMin (fun n => u ≤ s ∧ B*(s-u) ≤ n*s) C) : C = 0 := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (A x y z b : Nat) (_ : IsMin (fun n => (3*A*(x+y+z)+n)*(27*(x*y*z)) ≤ n^4 + 3*A*n*(27*(x*y*z))) b) : 0 < y := by core_arith
-- A balance that is missing: either the level is zero as well, or the amplification counts for nothing.
example (A x z s u B C i : Nat) (_ : 0 < A) (_ : u < s) (_ : i < 2)
    (_ : IsMin (fun n => (4*A*(x+z)+n)*(4*(x*z)) ≤ n^3 + 4*A*n*(4*(x*z))) B)
    (_ : IsMin (fun n => u ≤ s ∧ B*(s-u) ≤ n*s) C) :
    ∃ n, IsMin (fun n => C^3 + 4*A*C*(4*((if ¬0 = i then x else n)*(if ¬1 = i then z else n))) ≤
      (4*A*((if ¬0 = i then x else n)+(if ¬1 = i then z else n))+C)*(4*((if ¬0 = i then x else n)*(if ¬1 = i then z else n)))) n := by core_arith

/-! ### A share of a share that is rounded up

`y` is the part of `1+D` that remains, rounded up, so it is at most `1+D`. The bound is a sum, it counts
under the outer quotient, and no product of the words wraps because of it. -/

section
variable (x D s b y f p : Nat) (_ : x ≤ 10^30) (_ : D ≤ 2^112) (_ : b < s) (_ : s < modulus) (_ : f ≤ 5*10^9)
  (_ : y = if (1+D)*(s-b) ≤ 0 then 0 else ((1+D)*(s-b)-1)/s+1)
include x D s b y f p

example (c : Nat) (_ : c ≤ s) (_ : 0 < s) : x*((D*c+c-1)/s) ≤ x*D := by core_arith
example : x*y/(1+D) ≤ x := by core_arith
example (q r u w g : Nat) (_ : q = x*y%modulus) (_ : q < modulus) (_ : p = q/((1+D)%modulus)) (_ : p < modulus)
    (_ : g = 3*f%modulus) (_ : g < modulus)
    (_ : r = (((p+modulus-x)%modulus ^^^ (x+modulus-p)%modulus) * if p < x then 1 else 0)%modulus) (_ : r < modulus)
    (_ : u = g>>>3*((p+modulus-x)%modulus ^^^ r)%modulus) (_ : u < modulus) (_ : w = u/10^10) (_ : w < modulus) :
    (x+modulus-w)%modulus = x - (if p < x then x-p else p-x)*g>>>3/10^10 := by core_arith
-- Rounded up, the part can be all of `1+D`.
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example : y ≤ D := by core_arith
end

/-! ### Upper words of differences

The outer remainder takes away the inner ones, so the upper word of `a-b` stands in products and sums without its own. -/

example (a b x y k : Nat) (le : b ≤ a) (hx : x = a/modulus%modulus) (hy : y = b/modulus%modulus) :
    k*(modulus + x - y - flag (a%modulus < b%modulus))%modulus = k*((a-b)/modulus)%modulus := by core_arith
-- On a path that knows the borrow it is the number one.
example (a b x y k : Nat) (le : b ≤ a) (borrow : a%modulus < b%modulus) (hx : x = a/modulus%modulus) (hy : y = b/modulus%modulus) :
    k*(modulus + x - y - 1)%modulus = k*((a-b)/modulus)%modulus := by core_arith
example (a b x y k n : Nat) (le : b ≤ a) (hx : x = a/modulus%modulus) (hy : y = b/modulus%modulus) :
    (n + k*(modulus + x - y - flag (a%modulus < b%modulus)))%modulus = (n + k*((a-b)/modulus))%modulus := by core_arith
-- The third word of a difference.
example (a b x y k : Nat) (le : b ≤ a) (hx : x = a/(modulus*modulus)%modulus) (hy : y = b/(modulus*modulus)%modulus) :
    k*(modulus + x - y - flag (a%(modulus*modulus) < b%(modulus*modulus)))%modulus = k*((a-b)/(modulus*modulus))%modulus := by core_arith
-- A number of three words that is moved by 93 or 27 bits. Each new word comes from two of the old ones.
example (d k : Nat) : (modulus*(d/modulus%modulus/2^93) + (d/2^93%modulus + modulus*2^163*(d/(modulus*modulus))))/k = d/2^93/k := by
  core_arith
example (d k : Nat) : k*(modulus*(d/modulus%modulus/2^93) + (d/2^93%modulus + modulus*2^163*(d/(modulus*modulus)))) = k*(d/2^93) := by
  core_arith
example (d k : Nat) : k*(d/modulus%modulus/2^27 + 2^229*(d/(modulus*modulus))%modulus) = k*(d/(modulus*2^27)%modulus) := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (d k : Nat) : (modulus*(d/modulus%modulus/2^93) + (d/2^93%modulus + modulus*2^162*(d/(modulus*modulus))))/k = d/2^93/k := by
  core_arith
-- A negative difference has other upper words.
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (a b x y k : Nat) (hx : x = a/modulus%modulus) (hy : y = b/modulus%modulus) :
    k*(modulus + x - y - flag (a%modulus < b%modulus))%modulus = k*((a-b)/modulus)%modulus := by core_arith
-- The carry of a sum in the form of a choice, with a factor.
example (a b c : Nat) (ha : a < modulus) (hb : b < modulus) :
    (c * if (a+b)%modulus < a then 1 else 0) + c*((a+b)%modulus)/modulus = c*(a+b)/modulus := by core_arith
-- The low word of a quotient by an unknown number, with the dividend as a product in one place and as a sum in another.
example (a b c w : Nat) : (modulus*(c*(a+b)/modulus - (a*c+b*c)/(modulus*w)*w) + c*(a+b)%modulus)/w = (a+b)*c/w%modulus := by
  core_arith
-- Two parts of a quotient by a number, with the factors of the dividend in another order.
example (a p : Nat) : (modulus*(105*10^18*a/(modulus*100)) + a*(105*10^18)/100%modulus)/p = 105*10^18*a/(100*p) := by core_arith
-- The middle word of a product of two numbers with two words each, with whole numbers in place of their low words.
example (a b i t : Nat) : ((a+b)/modulus*(i*t) + ((a+b)*(i*t/modulus) + (a+b)%modulus*(i*t%modulus)/modulus))%modulus =
    (a+b)*(i*t)/modulus%modulus := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (a b : Nat) : (a/modulus*b + a%modulus*(b%modulus)/modulus)%modulus = a*b/modulus%modulus := by core_arith
-- A bound of a difference is one of the number, which has one value left in one of the cases.
example (hi x y : Nat) (r : hi ≤ 257) (one : 0 < hi) (low : (2^hi/2/2)*(2^hi/2/2) ≤ x*y) :
    (if 255 < hi - 1 then 2^510 else 0) ≤ x*y := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (hi x y : Nat) (r : hi ≤ 257) (low : (2^hi/2/2)*(2^hi/2/2) ≤ x*y) :
    (if 254 < hi - 1 then 2^510 else 0) ≤ x*y := by core_arith
-- A number of two words that is at most 2^256: the upper word is zero, or the lower one is.
example (P a b : Nat) (ha : a < modulus) (le : a + modulus*b ≤ modulus) (P_lt : P < modulus)
    (t : ¬ b*b % modulus = 0 ∨ P < a*a) : P < (a + modulus*b)*(a + modulus*b) := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (P a b : Nat) (ha : a < modulus) (le : a + modulus*b ≤ modulus + 1) (P_lt : P < modulus)
    (t : ¬ b*b % modulus = 0) : P + modulus*modulus ≤ (a + modulus*b)*(a + modulus*b) := by core_arith
-- The two words of a quotient that is too large, less a word.
example (X w r : Nat) (hX : X < 10000*2^257) (hr : r < modulus) (hw : ¬10000 < w) (w0 : ¬w = 0) (z : ¬X/w/modulus = 0)
    (l : X/w - r < modulus) : X/w%modulus < r := by core_arith
example (X w r : Nat) (hX : X < 10000*2^257) (hr : r < modulus) (hw : ¬10000 < w) (w0 : ¬w = 0) (l : X/w - r < modulus)
    (n : r ≤ X/w%modulus) : X/w/modulus = 0 := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (X w r : Nat) (hX : X < 10000*2^257) (hr : r < modulus) (hw : ¬10000 < w) (w0 : ¬w = 0) (l : X/w - r < modulus) :
    X/w/modulus = 0 := by core_arith

/-! ### A false condition of a loop is reported and not searched for -/

-- The size of the interval that a bisection leaves can be evaluated.
/-- error: core_arith: the condition is false for a = 2, b = 0 -/
#guard_msgs (error, substring := true) in
example (a b : Nat) (_ : b < a) (_ : ¬a-b = 1) : Math.clog (a-(a+b)/2) < Math.clog (a-b)-1 := by core_arith

open Lean Meta Elab Tactic Hence.Core.Tactic in
/-- Some numbers satisfy the facts and not the goal, and every fact was evaluated exactly. -/
elab "refuted_early" : tactic => withMainContext do
  if (← refuted? (← getMainGoal)).isNone then throwError "not refuted"
  admitGoal (← getMainGoal)

set_option warningAsError false in
/-- warning: declaration uses `sorry` -/
#guard_msgs in
example (m x : Nat) (_ : Math.Top (fun z => z*z ≤ m) x) (_ : 0 < m) (_ : (x+m/x)/2 < x) : x*x ≤ m+x := by refuted_early
-- true, so there is nothing to find
/-- error: not refuted -/
#guard_msgs in
example (m x : Nat) (_ : Math.Top (fun z => z*z ≤ m) x) (_ : 0 < m) (_ : (x+m/x)/2 < x) : m < (x+1)*(x+1) := by refuted_early
/-- error: not refuted -/
#guard_msgs in
example (a b : Nat) (_ : b < a) (_ : ¬a-b = 1) : Math.clog (a-(a+b)/2) < Math.clog (a-b) := by refuted_early
-- The rank of Newton's method: the greatest solution, and the number of rounds.
set_option warningAsError false in
/-- warning: declaration uses `sorry` -/
#guard_msgs in
example (a x : Nat) (_ : 0 < a) (_ : a < x) : ({p := [0,0,1], c := a} : Convex).root x*({p := [0,0,1], c := a} : Convex).root x < a := by
  refuted_early
/-- error: not refuted -/
#guard_msgs in
example (a x : Nat) (_ : 0 < a) (_ : a < x) : ({p := [0,0,1], c := a} : Convex).root x*({p := [0,0,1], c := a} : Convex).root x ≤ a := by
  refuted_early
set_option warningAsError false in
/-- warning: declaration uses `sorry` -/
#guard_msgs in
example (x : Nat) : steps (shrink 2 2 (2^64) 1) x ≤ 5 := by refuted_early
/-- error: not refuted -/
#guard_msgs in
example (x : Nat) : steps (shrink 2 2 (2^64) 1) x ≤ x := by refuted_early
-- True, but 0 is not a solution here, so halving would find a wrong number for `x = 5`. It says nothing instead.
/-- error: not refuted -/
#guard_msgs in
example (x : Nat) (_ : 5 ≤ x) (_ : x < 9) : ({p := [5], m := 1, c := 0} : Convex).root x = x := by refuted_early
-- `IsMax` is tested on some numbers only. Such an example is a hint and does not end the search.
/-- error: not refuted -/
#guard_msgs in
example (m x : Nat) (_ : Math.IsMax (fun z => z*z ≤ m) x) : x ≤ 2 := by refuted_early

/-! ### A share of a pool, taken out

`sh` of `S+1` shares are worth `a`, rounded down. That is a proper share of `A+1`, so `a ≤ A`, and no difference wraps.
The code compares two products of two words, first the upper ones and then the lower ones. -/

section
variable (A S sh a : Nat) (_ : S ≤ 2^128) (_ : A ≤ 2^128) (_ : sh ≤ S) (_ : a = (A*sh+sh)/(1+S))
include A S sh a

example (t : A < a ∨ ((1+(A+modulus-a))%modulus*(1+S)/modulus < (S+modulus-sh+1)%modulus*(1+A)/modulus ∨
    (1+S)*(1+(A+modulus-a))%modulus < (1+A)*(1+(S+modulus-sh))%modulus ∧
    (S+modulus-sh+1)%modulus*(1+A)/modulus = (1+(A+modulus-a))%modulus*(1+S)/modulus) ∨ S < sh) : False := by core_arith
-- The lower words alone say nothing, since the products can be `2^256`.
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (t : (1+S)*(1+(A+modulus-a))%modulus < (1+A)*(1+(S+modulus-sh))%modulus) : False := by core_arith
end

/-! ### A product with a sum of two words

The code multiplies the low word of `b+r` and its carry, which it tests against the greatest word. -/

section
variable (w W b r : Nat) (_ : 0 < W) (_ : W ≤ 10000) (_ : w ≤ W) (_ : b < modulus) (_ : r < modulus)
include w W b r

example : w*((b+r)%modulus)/modulus + w*(if modulus-1 < b+r then 1 else 0) = w*(b+r)/modulus := by core_arith
example (p : Nat) (_ : w*(if modulus-1 < b+r then 1 else 0) + w*((b+r)%modulus)/modulus < W) (_ : p ≤ (b+r)*w/W)
    (_ : (modulus*(w*((b+r)%modulus)/modulus + w*(if modulus-1 < b+r then 1 else 0) -
      W*((w*(if modulus-1 < b+r then 1 else 0) + w*((b+r)%modulus)/modulus)/W)) + w*(b+r)%modulus)/W < p) : False := by core_arith
-- The carry begins one above the greatest word.
/-- the condition is false for w = 1, b = 0, r = 2^256-1, W = 1 -/
#guard_msgs (error, substring := true) in
example : w*((b+r)%modulus)/modulus + w*(if modulus-2 < b+r then 1 else 0) = w*(b+r)/modulus := by core_arith
end

/-! A part above the upper end of its own field is zero, and a multiple of `2^256` goes without computing. -/

example (x z : Nat) (_ : x < modulus) (_ : z*2^238 ≤ 1) : x ||| z*2^238 = x := by core_arith
example (x z : Nat) (_ : x < modulus) (_ : z*2^238 ≤ 1) : z*2^238 ||| x = x := by core_arith
example (x : Nat) (_ : x < modulus) : (x*10^18/modulus + modulus)%modulus = x*10^18/modulus := by core_arith

/-! ### How large an optimum is

The code keeps a level in a word. Its property says nothing about words, but with a limit of the balances the level
has one as well, whatever the amplification `a` is. -/

section
variable (a x y z D : Nat) (_ : x ≤ 1000000000000000000000000000000) (_ : y*1000000000000 ≤ 1000000000000000000000000000000)
include a x y z D

example (_ : z*1000000000000 ≤ 1000000000000000000000000000000) (_ : Math.IsMax (fun n => n^4 + 3*a*n*(27*(x*(y*1000000000000)*(z*1000000000000))) ≤
    (3*a*(x+y*1000000000000+z*1000000000000)+n)*(27*(x*(y*1000000000000)*(z*1000000000000)))) D) :
    D < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by core_arith
-- the price of a share
example (s : Nat) (_ : ¬s = 0) (_ : Math.IsMin (fun n => (4*a*(x+y)+n)*(4*(x*y)) ≤ n^3 + 4*a*n*(4*(x*y))) D) :
    D*1000000000000000000/s < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by core_arith
-- one optimum behind another
example (s b E : Nat) (_ : ¬s = 0) (_ : b < s) (_ : Math.IsMin (fun n => (4*a*(x+y)+n)*(4*(x*y)) ≤ n^3 + 4*a*n*(4*(x*y))) D)
    (_ : Math.IsMax (fun n => n*s ≤ D*b) E) : E*1000000000000000000 < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by core_arith
-- `z` has no limit, and then the level has none.
/-- error: core_arith: no proof -/
#guard_msgs (error, substring := true) in
example (_ : Math.IsMin (fun n => (4*a*(x+z)+n)*(4*(x*z)) ≤ n^3 + 4*a*n*(4*(x*z))) D) : D < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by core_arith
-- The level reaches the sum of the balances, so a limit below it is false.
/-- error: core_arith -/
#guard_msgs (error, substring := true) in
example (_ : Math.IsMax (fun n => n ≤ x+y*1000000000000) D) : D*1000000000000000000000000000000000000000000000000 < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by core_arith
end

/-! ### A quotient by a choice of numbers

The unit of a coin depends on which coin it is, and a quotient by it is the choice of two quotients. -/

example (i x y : Nat) (_ : x ≤ 1000) (_ : y = x/(if i = 0 then 10 else 1)) : y ≤ 1000 := by core_arith
example (i x y : Nat) (_ : x ≤ 1000) (_ : ¬i = 0) (_ : y = x/(if ¬i = 0 then if ¬i = 1 then 10 else 5 else 1)) : y ≤ 200 := by core_arith
example (i x y : Nat) (_ : x ≤ 1000) (_ : y = (if i = 0 then 10 else 1)*x) : y ≤ 10000 := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (i x y : Nat) (_ : x ≤ 1000) (_ : y = x/(if i = 0 then 10 else 1)) : y ≤ 100 := by core_arith

/-! ### A quotient that is longer than a word

The code divides the number of two words `w*(b+r)` by `W` in two steps, and the dividend stands there in two forms. The
low word of the quotient is its remainder. Its upper part is known to the linear solver as a part of the whole. -/

section
variable (w W b r p X : Nat) (_ : ¬W = 0) (_ : W ≤ 10000) (_ : w ≤ W) (_ : b < modulus) (_ : r < modulus)
include w W b r

example : (modulus*(w*(b+r)/modulus - W*((b*w+r*w)/(modulus*W))) + w*(b+r)%modulus)/W = (b+r)*w/W%modulus := by core_arith
example (_ : p ≤ r) (_ : p ≤ (b+r)*w/W) (_ : (b+r)*w/W - p < modulus) (_ : ¬(b*w+r*w)/(modulus*W) = flag ((b+r)*w/W%modulus < p)) :
  False := by core_arith
-- Without the borrow the upper part can be one.
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (_ : p ≤ r) (_ : p ≤ (b+r)*w/W) (_ : (b+r)*w/W - p < modulus) : (b*w+r*w)/(modulus*W) = 0 := by core_arith
end
-- A decision that still has the name of the number next to a comparison with its digits.
example (Q p : Nat) (_ : p < modulus) (_ : Q - p < modulus) (_ : p ≤ Q) (_ : ¬Q/modulus = flag (Q%modulus < p)) : False := by core_arith

/-! ### The words of a dividend in two orders

The low word of the product is `b*a % 2^256`, the high one `a*b / 2^256`. What a division step leaves of the high word
meets the low word all the same, in the next digit and in the remainder. -/

section
variable (W a b : Nat) (_ : ¬W = 0)
include W a b

example : (modulus*(a*b/modulus%W) + b*a%modulus)/W = a*b/W%modulus := by core_arith
example : (modulus*(a*b/modulus%W) + b*a%modulus)%W = a*b%W := by core_arith
example : (modulus*(a*1000/modulus - W*(1000*a/(modulus*W))) + 1000*a%modulus)/W = a*1000/W%modulus := by core_arith
example : (modulus*(a*1000/modulus - W*(1000*a/(modulus*W))) + 1000*a%modulus)%W = a*1000%W := by core_arith
-- The words of two different products do not meet.
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example : (modulus*(a*1000/modulus%W) + 1001*a%modulus)%W = a*1000%W := by core_arith
end

/-! ### The words of a quotient whose dividend is written in two orders -/

example (a p : Nat) (_ : 0 < p) : (modulus*(105000000000000000000*a/(modulus*100)) + a*105000000000000000000/100%modulus)/p = 105000000000000000000*a/(100*p) := by core_arith
example (a b p : Nat) (_ : 0 < p) : (modulus*(b*a/(modulus*7)) + a*b/7%modulus)/p = a*b/(7*p) := by core_arith
-- The high word belongs to another quotient.
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (a b p : Nat) (_ : 0 < p) : (modulus*(b*a/(modulus*8)) + a*b/7%modulus)/p = a*b/(7*p) := by core_arith

/-! ### The two words of a quotient whose divisor contains a large number

The words `q` and `p` meet again, and nothing else is in the sum. The kernel gets a proof of `T/D = T/D`, not of `T/D+0`:
it would unfold the quotient first and count down from the `10^27` in the divisor, which has no end. -/

section
variable (a s b c q p r t : Nat) (_ : q < modulus) (_ : p < modulus)
include a s b c q p r t

example (_ : c ≤ b) (_ : b < modulus) (_ : c < modulus)
  (_ : Division.Inv (a*(s+1)) ((b+1000000000000000000000000000+modulus-c)%modulus) (q+p*modulus) (r+t*modulus))
  (_ : r+t*modulus < (b+1000000000000000000000000000+modulus-c)%modulus) :
  q+p*modulus+0 = a*(s+1)/((b+1000000000000000000000000000+modulus-c)%modulus) := by core_arith
example (_ : b < modulus)
  (_ : Division.Inv (a*(s+1)) ((b+1000000000000000000000000000)%modulus+b/2*modulus) (q+p*modulus) (r+t*modulus))
  (_ : r+t*modulus < (b+1000000000000000000000000000)%modulus+b/2*modulus) :
  q+p*modulus+0 = a*(s+1)/((b+1000000000000000000000000000)%modulus+b/2*modulus) := by core_arith
-- One more than the quotient.
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (_ : c ≤ b) (_ : b < modulus) (_ : c < modulus)
  (_ : Division.Inv (a*(s+1)) ((b+1000000000000000000000000000+modulus-c)%modulus) (q+p*modulus) (r+t*modulus))
  (_ : r+t*modulus < (b+1000000000000000000000000000+modulus-c)%modulus) :
  q+p*modulus+1 = a*(s+1)/((b+1000000000000000000000000000+modulus-c)%modulus) := by core_arith
end

/-! ### A constant that stands first in a difference

The code computes a fee rounded up as `(10000+30*a-1)/10000`, the specification says `(a*30+9999)/10000`. Inside of a
product these have to be the same number. -/

example (a s x : Nat) (_ : 0 < x) : s*(a-(10000+30*a-1)/10000)/x = s*(a-(a*30+9999)/10000)/x := by core_arith
example (a s x : Nat) (_ : 0 < x) : s*(a-(5+30*a-7)/10000)/x = s*(a-(a*30-2)/10000)/x := by core_arith
example (a s x f : Nat) (_ : 0 < x) (_ : modulus-1-f < s*(a-(10000+30*a-1)/10000)/x) (_ : f < modulus) : modulus-1 < f + s*(a-(a*30+9999)/10000)/x := by core_arith
-- Rounded down it is another number.
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (a s x : Nat) (_ : 0 < x) : s*(a-(10000+30*a-1)/10000)/x = s*(a-a*30/10000)/x := by core_arith

/-! ### An exact quotient whose dividend stands in two orders

The remainder and the borrow name `a*105`, the dividend is `105*a`. -/

example (a : Nat) : 41685152125433830352485554603127646827177194479630603054204730242848726670377*((105*a - a*5%100)%modulus/4 + 28948022309329048855892746252171976963317496166410141009864396001978282409984*(a*105/modulus%100 - flag (a*105%modulus < a*5%100)))%modulus = 105*a/100%modulus := by core_arith
example (a : Nat) (_ : a*5%100 ≤ a*105%modulus) : 41685152125433830352485554603127646827177194479630603054204730242848726670377*((105*a - a*5%100)%modulus/4 + 28948022309329048855892746252171976963317496166410141009864396001978282409984*(a*105/modulus%100))%modulus = 105*a/100%modulus := by core_arith
-- Without the borrow the high word can be one too large.
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (a : Nat) : 41685152125433830352485554603127646827177194479630603054204730242848726670377*((105*a - a*5%100)%modulus/4 + 28948022309329048855892746252171976963317496166410141009864396001978282409984*(a*105/modulus%100))%modulus = 105*a/100%modulus := by core_arith

/-! ### The product of two numbers that are longer than a word -/

example (x y a : Nat) (_ : a < modulus) : ((x+y)%modulus*a/modulus + (x+y)/modulus*a)%modulus = (x+y)*a/modulus%modulus := by core_arith
example (x y a b : Nat) : ((x+y)%modulus*((a+b)%modulus)/modulus + ((x+y)/modulus%modulus*((a+b)%modulus) + (a+b)/modulus%modulus*((x+y)%modulus))%modulus)%modulus = (x+y)*(a+b)/modulus%modulus := by core_arith
example (x y a b : Nat) (_ : x < modulus) (_ : y < modulus) (_ : b < modulus) (_ : (a+b)/modulus < 2^100) : (4*((x+y)%modulus*((a+b)%modulus))/modulus + 4*((a+b)*((x+y)/modulus)) + 4*((x+y)*((a+b)/modulus)))%modulus = 4*((x+y)*(a+b))/modulus%modulus := by core_arith
-- The third word of the product, with the carry of the middle ones as a test.
example (x y a b : Nat) (_ : x < modulus) (_ : y < modulus) : (x*((a+b)/modulus) + y*((a+b)/modulus) + (a+b)%modulus*((x+y)%modulus)/modulus)/modulus + flag ((x+y)*(a+b)/modulus%modulus < (a+b)%modulus*((x+y)/modulus)) = (x+y)*(a+b)/modulus^2 := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (x y a b : Nat) (_ : x < modulus) (_ : y < modulus) : (x*((a+b)/modulus) + y*((a+b)/modulus) + (a+b)%modulus*((x+y)%modulus)/modulus)/modulus = (x+y)*(a+b)/modulus^2 := by core_arith
-- One of the two partial products is missing.
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (x y a b : Nat) : ((x+y)%modulus*((a+b)%modulus)/modulus + (x+y)/modulus%modulus*((a+b)%modulus))%modulus = (x+y)*(a+b)/modulus%modulus := by core_arith

/-! ### An exact quotient whose words are a sum

The high word less its borrow comes before the low word, and `|||` has become `+`. Whether there is a borrow is not
known, and the rule must not need it. The value of the word then stands in all later facts instead of its parts. -/

example (X : Nat) : 17497318505782647647959833298358359970499013432084118253827876434457503633071*(3450873173395281893717377931138512726225554486085193277581262111899648*(X/modulus%31536000000000000000000000 - flag (X%modulus < X%31536000000000000000000000)) + (X - X%31536000000000000000000000)%modulus/33554432)%modulus = X/31536000000000000000000000%modulus := by core_arith
example (X i s : Nat) : s*((i + 17497318505782647647959833298358359970499013432084118253827876434457503633071*(3450873173395281893717377931138512726225554486085193277581262111899648*(X/modulus%31536000000000000000000000 - flag (X%modulus < X%31536000000000000000000000)) + (X - X%31536000000000000000000000)%modulus/33554432)%modulus)%modulus)%modulus = s*(i + X/31536000000000000000000000)%modulus := by core_arith
-- Without the borrow the high word is one too large.
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (X : Nat) : 17497318505782647647959833298358359970499013432084118253827876434457503633071*(3450873173395281893717377931138512726225554486085193277581262111899648*(X/modulus%31536000000000000000000000) + (X - X%31536000000000000000000000)%modulus/33554432)%modulus = X/31536000000000000000000000%modulus := by core_arith

/-! ### An exact quotient that is rounded up

The code takes the remainder of `a*b-1`. That it belongs to the dividend `a*b+c-1` needs `0 < a*b`, and the facts only say that
the factors are not zero. `s*(i+_)/x` hides the word from a linear search, so only the rule can find its value. -/

section
variable (a b c d i s x : Nat) (_ : a < modulus) (_ : b < modulus) (_ : c < modulus)
example (_ : 0 < a) (_ : 0 < b) : s*(i + 78156646155174841979727994598816262306175212592076161876661508869554232690281*(441711766194596082395824375185729628956870974218904739530401550323154944*((a*b + 999999999999999999)/modulus%1000000000000000000 - flag ((a*b + 999999999999999999)%modulus < (a*b - 1)%1000000000000000000)) + ((a*b + 999999999999999999) - (a*b - 1)%1000000000000000000)%modulus/262144)%modulus)/x = s*(i + (a*b + 999999999999999999)/1000000000000000000%modulus)/x := by core_arith
example (_ : 0 < a) (_ : 0 < b) (_ : (a*b - 1)%1000000000000000000 ≤ (a*b + 999999999999999999)%modulus) : s*(i + 78156646155174841979727994598816262306175212592076161876661508869554232690281*(441711766194596082395824375185729628956870974218904739530401550323154944*((a*b + 999999999999999999)/modulus%1000000000000000000) + ((a*b + 999999999999999999) - (a*b - 1)%1000000000000000000)%modulus/262144)%modulus)/x = s*(i + (a*b + 999999999999999999)/1000000000000000000%modulus)/x := by core_arith
example (_ : 0 < a) (_ : 0 < b) (_ : 0 < c) : s*(i + 78156646155174841979727994598816262306175212592076161876661508869554232690281*(441711766194596082395824375185729628956870974218904739530401550323154944*((a*(if c < b then c else b) + 999999999999999999)/modulus%1000000000000000000 - flag ((a*(if c < b then c else b) + 999999999999999999)%modulus < (a*(if c < b then c else b) - 1)%1000000000000000000)) + ((a*(if c < b then c else b) + 999999999999999999) - (a*(if c < b then c else b) - 1)%1000000000000000000)%modulus/262144)%modulus)/x = s*(i + (a*(if c < b then c else b) + 999999999999999999)/1000000000000000000%modulus)/x := by core_arith
-- A factor can itself be a quotient that is rounded up. By a number `d` it is not zero if its dividend is not.
example (d : Nat) (_ : d < modulus) (_ : 0 < a) (_ : 0 < b) (_ : 0 < d) : s*(i + 78156646155174841979727994598816262306175212592076161876661508869554232690281*(441711766194596082395824375185729628956870974218904739530401550323154944*((a*((b + d - 1)/d) + 999999999999999999)/modulus%1000000000000000000 - flag ((a*((b + d - 1)/d) + 999999999999999999)%modulus < (a*((b + d - 1)/d) - 1)%1000000000000000000)) + ((a*((b + d - 1)/d) + 999999999999999999) - (a*((b + d - 1)/d) - 1)%1000000000000000000)%modulus/262144)%modulus)/x = s*(i + (a*((b + d - 1)/d) + 999999999999999999)/1000000000000000000%modulus)/x := by core_arith
-- A product with zero is zero, and there the code computes something else.
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (d : Nat) (_ : 0 < d) (_ : d < modulus) : 0 < (b + d - 1)/d := by core_arith
example (d : Nat) (_ : 0 < d) (_ : d < modulus) (_ : 0 < b) : 0 < (b + d - 1)/d := by core_arith
example (d : Nat) (_ : 0 < d) (_ : d < modulus) (_ : 2 ≤ b) : 0 < (b + d - 2)/d := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (d : Nat) (_ : 0 < d) (_ : d < modulus) (_ : 0 < b) : 0 < (b + d - 2)/d := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (_ : 0 < b) : 78156646155174841979727994598816262306175212592076161876661508869554232690281*(441711766194596082395824375185729628956870974218904739530401550323154944*((a*b + 999999999999999999)/modulus%1000000000000000000 - flag ((a*b + 999999999999999999)%modulus < (a*b - 1)%1000000000000000000)) + ((a*b + 999999999999999999) - (a*b - 1)%1000000000000000000)%modulus/262144)%modulus = (a*b + 999999999999999999)/1000000000000000000%modulus := by core_arith
end

/-! ### Two numbers under one bound

A deposit takes only what the holdings leave under the cap, and an amplification on its way between two values stays
between them. The parts one by one would give twice as much for each sum, which is too much for the product. -/

section
variable (s0 s1 t t0 t1 x0 x1 x2 r0 r1 r2 c0 c1 c2 : Nat) (_ : s1 < 10^6) (_ : s0 < s1) (_ : 0 < s0) (_ : t0 ≤ t) (_ : t < t1)
  (_ : r0+c0 ≤ 10^30) (_ : x0 ≤ 10^30-c0-r0) (_ : r1+c1 ≤ 10^18) (_ : x1 ≤ 10^18-(r1+c1)) (_ : r2+c2 ≤ 10^18) (_ : x2 ≤ 10^18-c2-r2)
include s0 s1 t t0 t1 x0 x1 x2 r0 r1 r2 c0 c1 c2

example : 27*10^24*((s0+(t-t0)*(s1-s0)/(t1-t0))*3-1)*((r0+x0)*((x1+r1)*(x2+r2))) ≤ 2^328-1 := by core_arith
example : (s0+(t-t0)*(s1-s0)/(t1-t0))*((r0+x0)*((x1+r1)*(x2+r2))) ≤ 10^72 := by core_arith
example : (x0+(c0+r0))*(x1+(c1+r1)) ≤ 10^48 := by core_arith
end

-- All of the cap can be in use, so nothing less is a bound.
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (x r c : Nat) (_ : r+c ≤ 10^30) (_ : x ≤ 10^30-c-r) : 3*(r+x) ≤ 3*10^30-1 := by core_arith

/-! ### What leaves an entry of a table

A part `paid` of the amount in the units of coin `i` goes out, and a share `a/10^10` of the rest is kept. Both together
are at most the entry of this coin, which stands there with the index `i` and with each number that it can be. -/

section
variable (s : String → List Nat → Nat) (i n paid kept a : Nat) (_ : i < 3) (_ : a ≤ 10000000000)
  (_ : paid ≤ (if ¬i = 0 then if ¬i = 1 then s "r" [2]*1000 else s "r" [1]*1000 else s "r" [0])/(if ¬i = 0 then 1000 else 1))
include s i n paid kept a

example (_ : kept = ((if ¬i = 0 then if ¬i = 1 then s "r" [2]*1000 else s "r" [1]*1000 else s "r" [0])/(if ¬i = 0 then 1000 else 1) - paid)*a/10000000000) :
    paid + kept ≤ s "r" [i] := by core_arith
-- The share can be more than all of the rest.
/-- error: core_arith -/
#guard_msgs (error, substring := true) in
example (_ : kept = ((if ¬i = 0 then if ¬i = 1 then s "r" [2]*1000 else s "r" [1]*1000 else s "r" [0])/(if ¬i = 0 then 1000 else 1) - paid)*a/9999999999) :
    paid + kept ≤ s "r" [i] := by core_arith
-- Without the limit of `i` it is some entry, about which nothing is known.
/-- error: core_arith -/
#guard_msgs (error, substring := true) in
example (j : Nat) (_ : n = s "r" [0]) (_ : n ≤ 5) : s "r" [j] ≤ 5 := by core_arith
end

/-! ### A quotient by an unknown in an equation. The facts that fix it are products with its divisor. -/
example (u c a b r : Nat) (_ : 0 < u) (_ : (u+c)*r ≤ b+a) (_ : b+a < (r+1)*(u+c)) : r = (a+b)/(c+u) := by core_arith
example (x y a z : Nat) (_ : 0 < x) (_ : 0 < y) (_ : x*y ≤ (x+a)*z) (_ : (x+a)*z < x*y + (x+a)) :
    z = (x*y-1)/(a+x)+1 := by core_arith
-- The band is one wider than the divisor.
/-- error: core_arith -/
#guard_msgs (error, substring := true) in
example (x q b : Nat) (_ : 0 < x) (_ : x*q ≤ b) (_ : b ≤ (q+1)*x) : q = b/x := by core_arith
-- Rounded up it is one more, but not if the division is exact.
/-- error: core_arith -/
#guard_msgs (error, substring := true) in
example (x y t : Nat) (_ : 0 < x) (_ : t ≤ x*y) (_ : x*y < t+x) : y = t/x + 1 := by core_arith

/-! ### A difference of words with an offset on both sides. The kernel must not count to the modulus. -/
example (A u : Nat) (_ : A < 2^113) (_ : u < 2^113) (_ : u < (A+1) % modulus) :
    ((A+1)%modulus + modulus - (u+1)%modulus) % modulus = A-u := by core_arith
/-- error: core_arith -/
#guard_msgs (error, substring := true) in
example (A u : Nat) (_ : A < 2^113) (_ : u < 2^113) (_ : u < (A+1) % modulus) :
    ((A+2)%modulus + modulus - (u+1)%modulus) % modulus = A-u := by core_arith

-- After a check for an underflow, a difference that is not zero says that the greater number is not zero.
example (_ : ¬x = a) (_ : a ≤ x) (_ : ¬y = b) (_ : b ≤ y) (_ : ¬z = c) (_ : c ≤ z) (_ : 1 ≤ w) : 40 < 27*(x*(y*(z*(w*3-1)))) := by
  core_arith
example (_ : a ≤ x) (_ : ¬0 = (x + modulus - a)%modulus) (_ : b ≤ y) (_ : ¬0 = (y + modulus - b)%modulus) (_ : c ≤ z)
    (_ : ¬0 = (z + modulus - c)%modulus) (_ : x ≤ 1000) (_ : y ≤ 1000) (_ : z ≤ 1000) (_ : 1 ≤ w) (_ : w ≤ 1000) :
    40 < 27*(x*(y*(z*(w*3-1)))) := by core_arith
-- Without the check it says nothing.
/-- error: core_arith -/
#guard_msgs (error, substring := true) in
example (_ : ¬x = a) (_ : ¬y = b) (_ : 1 ≤ w) : 40 < 27*(x*(y*(w*3-1))) := by core_arith

-- The remainder of a number with two words, computed from the words: the kernel must not look into the number, where a
-- comparison with a product of `2^256` would take it minutes.
example (a w x y z : Nat) :
    (3129639936*((a * if x < (y + flag (w < z) * modulus) then (y + flag (w < z) * modulus) - x else x - (y + flag (w < z) * modulus))/modulus) + (a * if x < (y + flag (w < z) * modulus) then (y + flag (w < z) * modulus) - x else x - (y + flag (w < z) * modulus))%modulus)%10000000000 =
      (a * if x < (y + flag (w < z) * modulus) then (y + flag (w < z) * modulus) - x else x - (y + flag (w < z) * modulus))%10000000000 := by core_arith

/-! ### A number and a literal are subtracted from a product

The code rounds `(p*h - l)/p` up as `1 + (p*h - l - 1)/p`. The literal has become one number with the modulus. -/

section
variable (h p l : Nat) (_ : h ≤ 2^112) (_ : p ≤ 2^112) (_ : l < modulus)
include h p l

example (_ : ¬ h*p ≤ l) : 1 + (modulus-1 + p*h - l)%modulus/p = 1 + (p*h - l - 1)/p := by core_arith
-- If both can be equal, the difference is negative and wraps.
/-- error: core_arith -/
#guard_msgs (error, substring := true) in
example (_ : l ≤ h*p) : 1 + (modulus-1 + p*h - l)%modulus/p = 1 + (p*h - l - 1)/p := by core_arith
end

/-! Sums inside a product. A deposit `a` and the balance `r` stay below a cap together with the fees `c`. Read one
by one each sum would count twice, and three of them eight times. -/
section
variable (a b c r s t f g h : Nat) (_ : a+f+r ≤ 10^30) (_ : (b+g+s)*10^12 ≤ 10^30) (_ : (c+h+t)*10^12 ≤ 10^30)
include a b c r s t f g h
example : (c+t)*((a+r)*(b+s)) ≤ 10^66 := by core_arith
example : 27*((c+t)*((a+r)*(b+s))) + 5*(a+r) < 28*10^66 := by core_arith
example : (c+t)%modulus*((a+r)%modulus*((b+s)%modulus)%modulus)%modulus*10^24%modulus = 10^24*((c+t)*(a+r)*(b+s))%modulus := by core_arith
-- The same after fees `u`, `v` and `w` are taken from the sums.
example (u v w : Nat) (_ : u < a+r) (_ : v < b+s) (_ : w < c+t) :
    ((c+t+modulus-w)%modulus*((a+r+modulus-u)%modulus*((b+s+modulus-v)%modulus)%modulus)%modulus*7) ≤ 7*10^66 := by core_arith
-- The bound is reached, so one less is false.
/-- error: core_arith: no proof -/
#guard_msgs (error, substring := true) in
example : (c+t)*((a+r)*(b+s)) ≤ 10^66-1 := by core_arith
end

/-! A share that is rounded up is at most the amount. The table can know something worse about it before, as here
from a comparison with its dividend, and must still learn that. -/
section
variable (w a b y : Nat) (_ : w ≤ 2^112) (_ : b < a) (_ : a < modulus) (_ : (w*(a-b)+(a-b)-1)/a ≤ w*(a-b)+(a-b)-1)
include w a b y
example : (1+(w*(a-b)+(a-b)-1)/a)*(1+(w*(a-b)+(a-b)-1)/a) ≤ (1+2^112)*(1+2^112) := by core_arith
example (_ : y = 1+(w*(a-b)+(a-b)-1)/a) : 0 < y*(y*(y*y)) % modulus + y*(y*(y*y))/modulus % modulus * modulus := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (_ : y = 1+(w*(a-b)+(a-b)-1)/a) : y ≤ w := by core_arith
end

/-! Two numbers that differ, one of them at most the other: the greater one is not zero. The code tests in either order
whether something remains after a payment. -/
section
variable (a b r s : Nat) (_ : a < modulus) (_ : b < modulus) (_ : r ≤ 10^30) (_ : s ≤ 10^18)
include a b r s
example (_ : ¬(r+modulus-a) % modulus = 0) (_ : a ≤ r) (_ : ¬(s+modulus-b) % modulus = 0) (_ : b ≤ s) : 2^80 ≤ 27*10^24*(r*s) := by core_arith
example (_ : a ≤ r) (_ : ¬(r+modulus-a) % modulus = 0) (_ : b ≤ s) (_ : ¬(s+modulus-b) % modulus = 0) : 2^80 ≤ 27*10^24*(r*s) := by core_arith
example (_ : ¬r = a) (_ : a ≤ r) (_ : ¬b = s) (_ : b ≤ s) : 2 ≤ 3*(r*s) := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (_ : ¬r = a) (_ : a ≤ r) (_ : b ≤ s) : 2 ≤ 3*(r*s) := by core_arith
end

/-! A choice between two words without a jump, with the flag as the second factor. A product that is zero has a
factor that is zero, and the choice has none if neither of its numbers is. -/

example (p : Prop) [Decidable p] (x y : Nat) : x ^^^ (x ^^^ y) * flag p = if p then y else x := by core_arith
example (p : Prop) [Decidable p] (x y : Nat) : (x ^^^ y) * flag p ^^^ y = if p then x else y := by core_arith
section
variable (i a x y : Nat) (_ : i < 3) (_ : a ≤ 1000000) (_ : x ≤ 2^100) (_ : y ≤ 2^100) (_ : 0 < a) (_ : ¬x = 0)
  (_ : a * (x ^^^ (x ^^^ y) * flag (i = 1)) % modulus = 0)
include i a x y

example (_ : ¬y = 0) : False := by core_arith
example : i = 1 := by core_arith
-- With `i = 1` the choice is `y`, and this is zero.
example : True := by
  refuted ¬i = 1 ∨ ¬y = 0
  trivial
end

/-! ### A number with itself. The two sides can look different until a difference of words is computed. -/
example (a g n : Nat) (_ : g ≤ a) (_ : a ≤ n) (_ : n < modulus) : ((a + modulus - g) % modulus) ^^^ (a - g) ≤ 5 := by core_arith
example (x : Nat) : (x &&& x) + (x ||| x) = 2*x := by core_arith
/-- error: core_arith -/
#guard_msgs (error, substring := true) in
example (x y : Nat) (_ : x ≤ 9) (_ : y ≤ 9) : x ^^^ y ≤ 5 := by core_arith

/-! A goal after a `have`: Lean puts a note around it, and the rules have to see its form nevertheless. -/

section
variable (x y s b : Nat) (_ : 0 < x) (_ : 0 < y) (_ : 0 < s)
include x y s

example : Math.IsMax (fun b => b * (1000*x + 997*s) ≤ 997 * s * y) (997*s*y/(1000*x+997*s)) := by
  have : 0 < x + s := by core_arith
  core_arith
/-- error: core_arith: the condition is false -/
#guard_msgs (error, substring := true) in
example : Math.IsMax (fun b => b * (1000*x + 997*s) ≤ 997 * s * y) (997*s*y/(1000*x+996*s)) := by
  have : 0 < x + s := by core_arith
  core_arith
end

/-! A difference with a quotient that is zero. `C - D/p ≤ 0` says the same as the goal, and two inequalities in place of
the equation would never end. No values satisfy the cubes, and no rule shows it, so the answer must come from the rules
themselves and not from the budget. -/
/-- error: core_arith: no proof (no rule applies) -/
#guard_msgs (error, substring := true) in
example (x y z C D p : Nat) (_ : 0 < x) (_ : 0 < y) (_ : 0 < p) (_ : x*x*x + y*y*y = z*z*z) : C - D/p = 0 := by
  core_arith

/-! ### Numbers that lie between each other

The bound of each of them asks for the bounds of all others, and they come back to it. Without the results on the
way every order of the nine numbers would be computed. -/

set_option maxHeartbeats 50000 in
example (x0 x1 x2 x3 x4 x5 x6 x7 x8 y : Nat)
    (_ : x0 ≤ x1+y) (_ : x0 ≤ x2+y) (_ : x0 ≤ x3+y) (_ : x0 ≤ x4+y) (_ : x0 ≤ x5+y) (_ : x0 ≤ x6+y) (_ : x0 ≤ x7+y)
    (_ : x0 ≤ x8+y) (_ : x1 ≤ x0+y) (_ : x1 ≤ x2+y) (_ : x1 ≤ x3+y) (_ : x1 ≤ x4+y) (_ : x1 ≤ x5+y) (_ : x1 ≤ x6+y)
    (_ : x1 ≤ x7+y) (_ : x1 ≤ x8+y) (_ : x2 ≤ x0+y) (_ : x2 ≤ x1+y) (_ : x2 ≤ x3+y) (_ : x2 ≤ x4+y) (_ : x2 ≤ x5+y)
    (_ : x2 ≤ x6+y) (_ : x2 ≤ x7+y) (_ : x2 ≤ x8+y) (_ : x3 ≤ x0+y) (_ : x3 ≤ x1+y) (_ : x3 ≤ x2+y) (_ : x3 ≤ x4+y)
    (_ : x3 ≤ x5+y) (_ : x3 ≤ x6+y) (_ : x3 ≤ x7+y) (_ : x3 ≤ x8+y) (_ : x4 ≤ x0+y) (_ : x4 ≤ x1+y) (_ : x4 ≤ x2+y)
    (_ : x4 ≤ x3+y) (_ : x4 ≤ x5+y) (_ : x4 ≤ x6+y) (_ : x4 ≤ x7+y) (_ : x4 ≤ x8+y) (_ : x5 ≤ x0+y) (_ : x5 ≤ x1+y)
    (_ : x5 ≤ x2+y) (_ : x5 ≤ x3+y) (_ : x5 ≤ x4+y) (_ : x5 ≤ x6+y) (_ : x5 ≤ x7+y) (_ : x5 ≤ x8+y) (_ : x6 ≤ x0+y)
    (_ : x6 ≤ x1+y) (_ : x6 ≤ x2+y) (_ : x6 ≤ x3+y) (_ : x6 ≤ x4+y) (_ : x6 ≤ x5+y) (_ : x6 ≤ x7+y) (_ : x6 ≤ x8+y)
    (_ : x7 ≤ x0+y) (_ : x7 ≤ x1+y) (_ : x7 ≤ x2+y) (_ : x7 ≤ x3+y) (_ : x7 ≤ x4+y) (_ : x7 ≤ x5+y) (_ : x7 ≤ x6+y)
    (_ : x7 ≤ x8+y) (_ : x8 ≤ x0+y) (_ : x8 ≤ x1+y) (_ : x8 ≤ x2+y) (_ : x8 ≤ x3+y) (_ : x8 ≤ x4+y) (_ : x8 ≤ x5+y)
    (_ : x8 ≤ x6+y) (_ : x8 ≤ x7+y)
    (_ : y ≤ 5) (_ : x8 ≤ 5) : x1*y ≤ 50 := by core_arith

/-! ### The number of a coin

The code keeps the two other balances in words and tests a polynomial in its own order. The specification chooses in
the middle of a product which balance the unknown stands for, and writes the share of the fee the other way round.
Three cases are enough: the words keep their names, and no case is needed for the sign of a difference. -/

section
variable (A Q z fee w1 w2 R1 R2 : Nat)

example (_ : 0 < 81*(A*((R1-3*fee/8*w1/10^10)*(R2-3*fee/8*w2/10^10))))
    (_ : (3*A*(z+(R1-w1*(fee*3/8)/10^10)+(R2-w2*(fee*3/8)/10^10))+(1+Q))*(27*(z*(R1-w1*(fee*3/8)/10^10)*(R2-w2*(fee*3/8)/10^10))) <
      (1+Q)^4 + 3*A*(1+Q)*(27*(z*(R1-w1*(fee*3/8)/10^10)*(R2-w2*(fee*3/8)/10^10)))) :
    1 + z*(27*((R1-3*fee/8*w1/10^10)*(R2-3*fee/8*w2/10^10))*(1+(3*(A*(R1-3*fee/8*w1/10^10))+(3*(A*(R2-3*fee/8*w2/10^10))+Q))) +
        z*(81*(A*((R1-3*fee/8*w1/10^10)*(R2-3*fee/8*w2/10^10))))) ≤
      81*(A*((R1-3*fee/8*w1/10^10)*(R2-3*fee/8*w2/10^10)))*(1+Q)*z + (1+Q)*((1+Q)*((1+Q)*(1+Q))) := by core_arith

set_option maxHeartbeats 100000 in
example (i R0 X0 X1 X2 w0 y w N : Nat) (_ : i ≤ 2)
    (_ : w0 = if X0 < (if i = 0 then N else R0) then (if i = 0 then N else R0) - X0 else X0 - (if i = 0 then N else R0))
    (_ : w1 = if X1 < (if i = 1 then N else R1) then (if i = 1 then N else R1) - X1 else X1 - (if i = 1 then N else R1))
    (_ : w2 = if X2 < (if i = 2 then N else R2) then (if i = 2 then N else R2) - X2 else X2 - (if i = 2 then N else R2))
    (_ : y = if i = 0 then R1 - w1*(3*fee/8)/10^10 else R0 - w0*(3*fee/8)/10^10)
    (_ : w = if i = 0 then R2 - w2*(3*fee/8)/10^10 else if i = 1 then R2 - w2*(3*fee/8)/10^10 else R1 - w1*(3*fee/8)/10^10) :
    let r0 := if i = 0 then z else R0 - (if X0 < (if i = 0 then N else R0) then (if i = 0 then N else R0) - X0 else X0 - (if i = 0 then N else R0))*(fee*3/8)/10^10
    let r1 := if i = 1 then z else R1 - (if X1 < (if i = 1 then N else R1) then (if i = 1 then N else R1) - X1 else X1 - (if i = 1 then N else R1))*(fee*3/8)/10^10
    let r2 := if i = 2 then z else R2 - (if X2 < (if i = 2 then N else R2) then (if i = 2 then N else R2) - X2 else X2 - (if i = 2 then N else R2))*(fee*3/8)/10^10
    (3*A*(r0+r1+r2)+(1+Q))*(27*(r0*r1*r2)) < (1+Q)^4 + 3*A*(1+Q)*(27*(r0*r1*r2)) ↔
      1 + z*(27*(y*w)*(1+(3*(A*y)+(3*(A*w)+Q))) + z*(81*(A*(y*w)))) ≤ 81*(A*(y*w))*(1+Q)*z + (1+Q)*((1+Q)*((1+Q)*(1+Q))) := by
  intro r0 r1 r2; subst r0 r1 r2; core_arith
end

-- The number that the loop has found stands in two words, and the upper one is zero by a later fact. The goal has its
-- short name.
set_option maxHeartbeats 200000 in
example (a b t e x y z w u v A n : Nat) (_ : 0 < a) (_ : a ≤ 10^6) (_ : 0 < b) (_ : b ≤ 10^6) (_ : x ≤ 10^30) (_ : y ≤ 10^18) (_ : z ≤ 10^18)
    (_ : 0 < x) (_ : 0 < y) (_ : 0 < z) (_ : w + u*modulus ≤ 2^112)
    (_ : (w+u*modulus)*(27*10^24*(x*(y*(z*((if t < e then a else b)*3-1)))) + (w+u*modulus)*((w+u*modulus)*(w+u*modulus))) ≤
      81*10^24*(x*(y*(z*(if t < e then a else b))))*(x+(10^12*y+10^12*z)))
    (_ : Math.Top (Math.Convex.mk [0,27*10^24*(x*(y*(z*((if t < e then a else b)*3-1)))),0,0,1] 0
      (81*10^24*(x*(y*(z*(if t < e then a else b))))*(x+(10^12*y+10^12*z)))).Below (w+u*modulus))
    (_ : A = if t < e then a else b) (_ : u = 0) (_ : v = w + u*modulus) :
    Math.IsMax (fun n => n^4 + 3*A*n*(27*(x*(y*10^12)*(z*10^12))) ≤ (3*A*(x+y*10^12+z*10^12)+n)*(27*(x*(y*10^12)*(z*10^12)))) v := by core_arith

/-! ### The same number on both sides. The kernel must not compare what is left part by part, or it counts to a factor. -/

open Lean Meta Elab Command in
/-- Simplifies each statement with the procedures of the engine alone and gives the proof to the kernel. -/
elab "kernel_sees " ts:term,+ : command => liftTermElabM do
  for t in ts.getElems do
    lambdaTelescope (← Term.elabTermAndSynthesize t none) fun xs p => do
      let ctx ← Simp.mkContext {implicitDefEqProofs := false} #[] (← getSimpCongrTheorems)
      let (r,_) ← Meta.simp p ctx #[← Hence.Core.Tactic.simprocs]
      let some h := r.proof? | throwError "nothing is simplified in {p}"
      let e ← mkEq p r.expr
      let type ← instantiateMVars (← mkForallFVars xs e)
      let value ← instantiateMVars (← mkLambdaFVars xs (← mkExpectedTypeHint h e))
      addDecl (.thmDecl {name := ← mkFreshId, levelParams := [], type, value})

set_option Elab.async false in
kernel_sees fun a p q s : Nat => a + 10^18 ≤ p*10^18 + q*s + 10^18, fun a p q s : Nat => p*10^18 + q*s + 10^18 ≤ a + 10^18,
  fun a p q s : Nat => a + 10^18 ≤ p*10^18 + q*s + 10^20, fun a p q s : Nat => a + 10^18 = p*10^18 + q*s + 10^18,
  fun a p q s : Nat => (a + 10^18 == p*10^18 + q*s + 10^18), fun a p q s : Nat => (a + 10^18 != p*10^18 + q*s + 10^18),
  fun a p q s : Nat => (a + 10^18) - (p*10^18 + q*s + 10^18), fun p q s : Nat => (p*10^18 + q*s + 10^18) - 10^18,
  fun a p q s : Nat => a + 10^17 + 9*10^17 ≤ p*10^18 + q*s + 10^18

-- `a+k+k` is read as `a+2*k`. Lean's own rules leave this to the kernel, which counts from `k` = 2^256-1 down to zero.
example (a : Nat) : a + 115792089237316195423570985008687907853269984665640564039457584007913129639935 + 115792089237316195423570985008687907853269984665640564039457584007913129639935 - 1 = a + 231584178474632390847141970017375815706539969331281128078915168015826259279869 := by simp only [countedSub]
example (a b : Nat) : (a + 115792089237316195423570985008687907853269984665640564039457584007913129639935 + 115792089237316195423570985008687907853269984665640564039457584007913129639935 = b + 1) = (a + 231584178474632390847141970017375815706539969331281128078915168015826259279869 = b) := by simp only [countedEq]
example (a b : Nat) : (a + 115792089237316195423570985008687907853269984665640564039457584007913129639935 + 115792089237316195423570985008687907853269984665640564039457584007913129639935 ≤ b + 1) = (a + 231584178474632390847141970017375815706539969331281128078915168015826259279869 ≤ b) := by simp only [countedLe]
example (a b : Nat) : (a + 3 + 115792089237316195423570985008687907853269984665640564039457584007913129639935 + 115792089237316195423570985008687907853269984665640564039457584007913129639935 - (b + 1)) = a + 231584178474632390847141970017375815706539969331281128078915168015826259279872 - b := by simp only [countedSub]
example (a b : Nat) : (a + 115792089237316195423570985008687907853269984665640564039457584007913129639935 + 115792089237316195423570985008687907853269984665640564039457584007913129639935 == b + 1) = (a + 231584178474632390847141970017375815706539969331281128078915168015826259279869 == b) := by simp only [countedBeq]
example (a b : Nat) : (a + 115792089237316195423570985008687907853269984665640564039457584007913129639935 + 115792089237316195423570985008687907853269984665640564039457584007913129639935 != b + 1) = (a + 231584178474632390847141970017375815706539969331281128078915168015826259279869 != b) := by simp only [countedBne]

-- The upper words of two numbers are ordered, and the lower ones only if the upper ones are equal.
example (a b c d : Nat) (_ : a*b%2^512 ≤ c*d%2^512 ∨ ¬a*b/2^512 = c*d/2^512) (_ : a*b/2^512 ≤ c*d/2^512) : a*b ≤ c*d := by core_arith

/-! ### A share that is the whole

The last holder leaves a vault: the divisor is a factor of the dividend. -/

example (x y : Nat) (_ : y ≠ 0) : x*y/y = x := by core_arith
example (x y : Nat) (_ : ¬0 = y) : y*x/y = x := by core_arith
example (x y z : Nat) (_ : z < y) : x - x*y/y = 0 := by core_arith
example (x y : Nat) (_ : 0 < y) : (x*y + y - 1)/y = x := by core_arith
example (x y : Nat) (_ : 0 < y) : (y*x + (y - 1))/y = x := by core_arith
example (x y : Nat) (_ : 0 < y) : x - ((x*y - 1)/y + 1) = 0 := by core_arith
example (x y : Nat) : x*y%y = 0 := by core_arith
example (x y r : Nat) (_ : r < y) : (y*x + r)%y = r := by core_arith
example (x y z : Nat) (_ : 0 < y) : x*y*z/y = x*z := by core_arith
example (x y z : Nat) (_ : 0 < y) (_ : 0 < z) : x*y*z/(z*y) = x := by core_arith
example (x y z : Nat) : z*(x*y)%y = 0 := by core_arith
example (a b x : Nat) : x*(a+b+1)/(a+b+1) = x := by core_arith
-- The divisor equals the factor only by other facts.
example (assets shares supply : Nat) (_ : ¬0 = shares) (_ : supply - shares = 0) (_ : shares ≤ supply) :
    assets - shares*assets/supply = 0 := by core_arith
example (assets shares supply : Nat) (_ : 0 < supply) (_ : supply = shares) :
    assets - ((assets*shares - 1)/supply + 1) = 0 := by core_arith
example (a s t u : Nat) (_ : 0 < t) (_ : s = t) (_ : t = u) : u*a*s/(t*t) = a := by core_arith
-- Without shares there is nothing to divide by.
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (x y : Nat) : x*y/y = x := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (x y : Nat) (_ : 0 < y) : (x*y - 1)/y = x := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (x y r : Nat) (_ : r ≤ y) (_ : 0 < y) : (x*y + r)/y = x := by core_arith

/-! ### There and back through a price

The first quotient times its divisor is at most its dividend, and the second divisor is a factor of that. -/

section
variable (x a s c g h : Nat)
example : x*s/a*a/s ≤ x := by core_arith
example (_ : g ≤ h) : a*(x*s/a)/s + g ≤ x + h := by core_arith
example : s*c*(x*a/(s*c))/a ≤ x := by core_arith
example : x*10^18/a*a/10^18 ≤ x := by core_arith
example : x*a/10^18*10^18/a ≤ x := by core_arith
example : x*(s+1)/(a+1)*(a+1)/(s+1) ≤ x := by core_arith
example (_ : x*s/a*a/s = c) : x - c + c = x := by core_arith
-- Up and up again is no less.
example (_ : 0 < a) (_ : 0 < s) (_ : 0 < x) : x ≤ (((x*s-1)/a+1)*a-1)/s+1 := by core_arith
example (_ : 0 < a) (_ : 0 < s) : x ≤ ((x*s+a-1)/a*a+s-1)/s := by core_arith
example (_ : h ≤ g) (_ : 0 < a) (_ : 0 < s) (_ : 2^256-1 < x+h) :
    2^256-1 < c+5 ∨ 2^256-1 < g + (1 + (a + a*((x*s-1)/a) - 1)/s) := by core_arith
-- Up and then down is no less either.
example (_ : 0 < a) (_ : 0 < s) : x ≤ (x*s+a-1)/a*a/s := by core_arith
-- Down and then up is no more.
example (_ : 0 < s) : (x*s/a*a+s-1)/s ≤ x := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (_ : 0 < a) (_ : 0 < s) : x ≤ x*s/a*a/s := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (_ : 0 < a) (_ : 0 < s) : (x*s+a-1)/a*a/s ≤ x := by core_arith
end

/-! ### The high word of a product, tested by an equation

`mulmod(u,q,2^256-1) - u*q` is compared with the borrow of this difference: they are equal if the product is a word. -/

example (u q a b : Nat) (_ : u < modulus) (_ : q < modulus) (_ : a = u*q%modulus) (_ : b = u*q%(modulus-1))
    (_ : ¬(b+modulus-a)%modulus = if b < a then 1 else 0) : modulus ≤ u*q := by core_arith
example (u q a b : Nat) (_ : u < modulus) (_ : q < modulus) (_ : a = u*q%modulus) (_ : b = u*q%(modulus-1))
    (_ : (if b < a then 1 else 0) = (b+modulus-a)%modulus) : a = u*q := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (u q a b : Nat) (_ : u < modulus) (_ : q < modulus) (_ : a = u*q%modulus) (_ : b = u*q%(modulus-1))
    (_ : ¬(b+modulus-a)%modulus = if b < a then 1 else 0) : modulus < u*q := by core_arith

/-! ### A product with a quotient as its factor is not zero

The code tests a number of two words for zero. A factor `u*q/i` that is not zero reads `i ≤ u*q` in normal form. -/

example (r u q i : Nat) (_ : r < modulus) (_ : u < modulus) (_ : q < modulus) (_ : 0 < i)
    (_ : ¬(r*(u*q/i)/modulus = 0 ∧ r*(u*q/i)%modulus = 0)) : i ≤ u*q ∧ 0 < r := by core_arith
example (r x d : Nat) (_ : 0 < r) (_ : 0 < d) (_ : d ≤ x) : (modulus-1 + r*(x/d))%modulus = (r*(x/d)-1)%modulus := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (r x d : Nat) (_ : 0 < r) (_ : 0 < d) (_ : d ≤ x+1) : 0 < r*(x/d) := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (r x d : Nat) (_ : 0 < r) (_ : d ≤ x) : 0 < r*(x/d) := by core_arith

/-! ### Both words of a number are zero

Behind the test of a guess, `high = 0 ∧ ¬low = 0`, the code tests `high = 0` once more. -/

example (u q i h l : Nat) (_ : 0 < i) (_ : i < modulus) (_ : l = u*q/i%modulus) (_ : h = u*q/i/modulus)
    (_ : ¬(¬(h = 0 ∧ ¬l = 0) ∧ h = 0)) : i ≤ u*q := by core_arith
example (u q i h l : Nat) (_ : 0 < i) (_ : i < modulus) (_ : l = u*q/i%modulus) (_ : h = u*q/i/modulus)
    (_ : ¬(h = 0 ∧ ¬l = 0)) (_ : h = 0) : u*q < i := by core_arith
example (a b : Nat) (_ : ¬(a = 0 ∧ b = 0) ∧ a = 0) : 0 < b := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (u q i h l : Nat) (_ : 0 < i) (_ : i < modulus) (_ : l = u*q/i%modulus) (_ : h = u*q/i/modulus)
    (_ : ¬(¬(h = 0 ∧ ¬l = 0) ∧ h = 0)) : i < u*q := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (a b : Nat) (_ : ¬(a = 0 ∧ b = 0) ∧ a = 0) : 1 < b := by core_arith

/-! ### A proper share leaves something

`q*d/s` is less than `d` for `q < s`, also if `d` is a difference or a part that was rounded down before. -/

section
variable (q s a d t v : Nat)
example (_ : q < s) (_ : 0 < d) : s + d - q - q*d/s > s - q := by core_arith
example (_ : q < s) (_ : s < a) : s + q*(a-s)/s < a := by core_arith
example (_ : q < s) (_ : s < a) (_ : a < 2^256) : s - q < a - q - q*(a-s)/s := by core_arith
example (b : Nat) (_ : q < s) (_ : s < a) (_ : t ≤ v) (_ : 0 < v) (_ : b = q*((a-s)*t/v)/s) : s - q < a - q - b := by core_arith
example (b : Nat) (_ : q < s) (_ : s < a) (_ : t ≤ v) (_ : 0 < v) (_ : b = q*(a-s)/s*t/v) : s - q < a - q - b := by core_arith
-- Several fractions, rounded once over the product of their divisors: one proper one is enough.
example (r w : Nat) (_ : q < s) (_ : 0 < d) (_ : t ≤ v) (_ : 0 < v) (_ : r ≤ w) (_ : 0 < w) : q*d*t*r/(s*v*w) < d := by core_arith
example (_ : q ≤ s) (_ : 0 < d) (_ : t < v) (_ : 0 < s) : q*d*t/(s*v) < d := by core_arith
example (_ : q < s) (_ : s < a) (_ : t ≤ v) (_ : 0 < v) (_ : a < 2^256) : s - q < a - q - q*(a-s)*t/(s*v) := by core_arith
example (r w : Nat) (_ : q < s) (_ : s < a) (_ : t ≤ v) (_ : 0 < v) (_ : r ≤ w) (_ : 0 < w) :
    s - q < a - q - q*(a-s)*t*r/(s*v*w) := by core_arith
example (_ : q < s) (_ : s < a) (_ : t ≤ 365) : s - q < a - q - q*(a-s)*t/(s*365) := by core_arith
example (b : Nat) (_ : q < s) (_ : s < a) (_ : t ≤ v) (_ : 0 < v) (_ : b*(s*v) ≤ q*(a-s)*t) : s - q < a - (q + b) := by core_arith
example (f : Nat) (_ : q < s) (_ : s < a) (_ : f ≤ 10000) : s - q < a - q - q*(a-s)*(10000-f)/(s*10000) := by core_arith
example (_ : q < s) (_ : s < a) (_ : t ≤ 50) : s - q < a - q - q*(a-s)*(2*t)/(s*100) := by core_arith
example (_ : q ≤ s) (_ : 0 < s) (_ : s < a) : s - q < a - q - q*(a-s)*60/(s*100) := by core_arith
example (p r w : Nat) (_ : q < s) (_ : s < a) (_ : t ≤ v) (_ : 0 < v) (_ : r ≤ w) (_ : 0 < w) (_ : p ≤ 100) :
    s - q < a - q - q*(a-s)*t*r*p/(s*v*w*100) := by core_arith
-- A divisor can have a sum as a factor.
example (_ : q < s) (_ : s < a) (_ : t ≤ v) (_ : 0 < v) : s - q < a - q - q*(a-s)*t/((s+1)*v) := by core_arith
example (w : Nat) (_ : q < s) (_ : s < a) (_ : 0 < v) : s - q < a - q - q*(a-s)*v/(s*(v+w)) := by core_arith
-- Rounded up, for all shares, without a surplus, or with more than the whole of it nothing may be left.
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (_ : q < s) (_ : 0 < d) : (q*d + s - 1)/s < d := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (_ : q ≤ s) (_ : 0 < s) (_ : 0 < d) : q*d/s < d := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (_ : q < s) : q*d/s < d := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (_ : q < s) (_ : 0 < d) (_ : 0 < v) : q*(d*t/v)/s < d := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (_ : q ≤ s) (_ : 0 < s) (_ : 0 < d) (_ : t ≤ v) (_ : 0 < v) : q*d*t/(s*v) < d := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (_ : q < s) (_ : 0 < d) (_ : t ≤ v) (_ : 0 < v) : (q*d*t + s*v - 1)/(s*v) < d := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (_ : q < s) (_ : 0 < d) (_ : t ≤ 51) : q*d*(2*t)/(s*100) < d := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (w : Nat) (_ : q ≤ s) (_ : 0 < s) (_ : 0 < d) (_ : 0 < v) : q*d*v/(s*(v+w)) < d := by core_arith
end

/-! ### The three words of a number beside other terms -/

example (a b c d : Nat) : (a*b*(c+1)%modulus + (a*b*(c+1)/modulus%modulus*modulus + a*b*(c+1)/modulus^2*modulus^2) - 1)/(d+1) + 1 =
    1 + (a*b*(c+1) - 1)/(d+1) := by core_arith
example (a b c d e : Nat) : e + (a*b*(c+1)%1000 + (a*b*(c+1)/1000%1000*1000 + a*b*(c+1)/1000000*1000000))/d ≤ (a*b*(c+1))/d + e := by core_arith
example (x y d e : Nat) : (e + (x*(y+1)/10%100*7 + x*(y+1)/1000*700))/d + e = e + (e + x*(y+1)/10*7)/d := by core_arith
-- The upper word has another factor.
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (x y d e : Nat) (_ : ¬d = 0) : (e + (x*(y+1)/10%100*7 + x*(y+1)/1000*70))/d + e = e + (e + x*(y+1)/10*7)/d := by core_arith

/-! ### A cap bounds the value that it lets through -/

example (x u a : Nat) (_ : u ≤ 1000) (_ : a < modulus) : (a + u*(if 10^30 < x then 10^30 else x))/modulus ≤ 1 := by core_arith
example (x u : Nat) (_ : u ≤ 1000) (_ : x < modulus) : u*(if x ≤ 10^30 then x else 10^30)%modulus = u*(if 10^30 < x then 10^30 else x) := by core_arith
example (x n : Nat) : n/(if x < 10 then 10 else x) ≤ n/10 := by core_arith
example (n s x u a r v V : Nat) (_ : x < modulus) (_ : V = if 1000 < x then 1000 else x) (_ : u ≤ 1000) (_ : a < modulus) (_ : r < modulus)
  (_ : r ≤ a+u*V+1) (_ : v = n*(s+1)/(a+u*V+1-r)) (_ : v < modulus)
  (_ : modulus ≤ n*(s+1)/((((a+u*V%modulus)%modulus+1)%modulus+modulus-r)%modulus + ((((if ((a+u*V%modulus)%modulus+1)%modulus < (a+u*V%modulus)%modulus
    then 1 else 0) + if (a+u*V%modulus)%modulus < a then 1 else 0)%modulus)+modulus-if ((a+u*V%modulus)%modulus+1)%modulus < r then 1 else 0)%modulus*modulus)) :
  False := by core_arith
-- A cap says nothing about the other number.
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (x y : Nat) (_ : y < modulus) : (if 10^30 < x then 10^30 else y) ≤ 10^30 := by core_arith

/-! ### A comparison that speaks of a quotient -/

example (n a h : Nat) (_ : ¬a = 0) (_ : ¬n/a + h/2 = 0) (_ : h ≤ 1) : a ≤ n := by core_arith
example (n v a b h : Nat) (_ : ¬a = 0) (_ : 7 ≤ n*v/(a+b) + h/2) (_ : h ≤ 1) : 7*b + 7*a ≤ v*n := by core_arith
example (n a h : Nat) (_ : ¬a = 0) (_ : n/a + h ≤ 6) : n < 7*a := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (n a h : Nat) (_ : ¬a = 0) (_ : ¬n/a + h/2 = 0) (_ : h ≤ 2) : a ≤ n := by core_arith

/-! ### Two fractions with a third one between them -/

example (a b x y u v : Nat) (_ : 0 < y) (_ : a*y ≤ b*x) (_ : x*v ≤ y*u) : a*v ≤ b*u := by core_arith
example (h d n : Nat) (_ : ¬d = 0) (_ : n ≤ d) (_ : d*10000 ≤ h*7500) : (d-n)*10000 ≤ (h - h*n/d)*7500 := by core_arith
example (h d n p : Nat) (_ : ¬d = 0) (_ : n ≤ d) (_ : d ≤ h*p) : d-n ≤ (h - h*n/d)*p := by core_arith
example (p o m : Nat) (_ : m < p) (_ : p ≤ 2*o) : p - m ≤ 2*(o - m*o/p) := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (a b x y u v : Nat) (_ : a*y ≤ b*x) (_ : x*v ≤ y*u) : a*v ≤ b*u := by core_arith
-- False for h = 3, d = 2, n = 1. It is refused, but the search does not find these numbers.
/-- error: core_arith: no proof -/
#guard_msgs (error, substring := true) in
example (h d n : Nat) (_ : ¬d = 0) (_ : n ≤ d) (_ : d*4 ≤ h*3) : (d-n)*4 ≤ (h - (h*n+d-1)/d)*3 := by core_arith

/-! ### A remainder as the bound of a quotient -/

example (X d Y : Nat) (_ : ¬d = 0) (_ : X/d ≤ Y % 7) (_ : 7*d ≤ X) : False := by core_arith
example (n v t o Y : Nat) (_ : ¬t = 0) (_ : 5*(n*v)/(5*t+o) ≤ Y % modulus) (_ : 5*modulus*t + modulus*o ≤ 5*(n*v)) :
    False := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (X d Y : Nat) (_ : ¬d = 0) (_ : X/d ≤ Y % 8) (_ : 7*d ≤ X) : False := by core_arith

/-! ### The parts of an amount

The sum of the rates has a number as its bound, and each part is rounded down. The bound has to be multiplied by the
amount before the linear solver can use it. One part may be rounded up, and from below one of them has to be. -/

section
variable (f a b c d s t : Nat)
example (_ : a+b ≤ 10000) : f*a/10000 + f*b/10000 ≤ f := by core_arith
example (_ : a+b ≤ 10000) (_ : s ≤ t) : s + (f*a/10000 + f*b/10000) ≤ t + f := by core_arith
example (_ : a+b+c < 10001) : f*a/10000 + f*b/10000 + f*c/10000 ≤ f := by core_arith
example (_ : a+b+c ≤ 10000) : f*a/10000 + f*b/10000 ≤ f := by core_arith
example (_ : 2*a+b ≤ 10000) : f*(2*a)/10000 + f*b/10000 ≤ f := by core_arith
example (_ : a+b ≤ 5000) : f*a/10000 + f*b/10000 ≤ f/2 := by core_arith
example (_ : a+b ≤ 10000) : f*s*a/10000 + f*s*b/10000 ≤ f*s := by core_arith
example (_ : a+b ≤ 10000) : (f*a+9999)/10000 + f*b/10000 ≤ f := by core_arith
example (_ : a+b ≤ 10000) : f*a/10000 ≤ f - f*b/10000 := by core_arith
example (_ : 10000 ≤ a+b) : f ≤ (f*a+9999)/10000 + f*b/10000 := by core_arith
-- a divisor that is no number, and a bound that is none
example (_ : 0 < d) (_ : a+b+c ≤ d) : f*a/d + f*b/d + f*c/d ≤ f := by core_arith
example (_ : a+b ≤ c) (_ : c ≤ 10000) : f*a/10000 + f*b/10000 ≤ f := by core_arith
-- a rate that has another one as its bound, and the sum is known for that one
example (_ : a+b+c ≤ 10000) (_ : d ≤ c) : f*a/10000 + f*d/10000 ≤ f := by core_arith
example (_ : a+b+c ≤ 10000) (_ : d ≤ c) : f*d/10000 ≤ f - f*a/10000 := by core_arith
example (_ : a ≤ c) (_ : b ≤ d) (_ : c+d ≤ 10000) : f*a/10000 + f*b/10000 ≤ f := by core_arith
example (_ : a ≤ c) (_ : b ≤ d) (_ : 10000 ≤ a+b) : f ≤ (f*c+9999)/10000 + f*d/10000 := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (_ : a+c ≤ 10000) (_ : d ≤ c+1) : f*a/10000 + f*d/10000 ≤ f := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (_ : a+c ≤ 10000) (_ : c ≤ d) : f*a/10000 + f*d/10000 ≤ f := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (_ : a+b ≤ 10001) : f*a/10000 + f*b/10000 ≤ f := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (_ : a+b ≤ 10000) : (f*a+9999)/10000 + (f*b+9999)/10000 ≤ f := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (_ : 10000 ≤ a+b) : f ≤ f*a/10000 + f*b/10000 := by core_arith
end

/-! ### A payout that is computed from a share

The price does not fall if no more is paid than the share `G`. What is paid is less a fee, or a part of `G`, or both. -/

section
variable (A T u G F o w Z : Nat)
example (_ : Z ≤ G) (_ : u ≤ T) (_ : G = u*(A+1)/(T+1)) (_ : G ≤ A) : (A+1)*(T-u+1) ≤ (A - Z + 1)*(T+1) := by core_arith
example (_ : o ≤ 10000) (_ : u ≤ T) (_ : G = u*(A+1)/(T+1)) (_ : G ≤ A) :
    (A+1)*(T-u+1) ≤ (A - G*o/10000 + 1)*(T+1) := by core_arith
example (_ : u ≤ T) (_ : G = u*(A+1)/(T+1)) (_ : G ≤ A) : (A+1)*(T-u+1) ≤ (A - (G-G/100) + 1)*(T+1) := by core_arith
example (_ : o+w ≤ 10000) (_ : u ≤ T) (_ : G = u*(A+1)/(T+1)) (_ : F = G/100) (_ : F*o/10000 + (G-F) + F*w/10000 ≤ A) :
    (A+1)*(T-u+1) ≤ (A - (F*o/10000 + (G-F) + F*w/10000) + 1)*(T+1) := by core_arith
example (_ : o+w ≤ 10000) (_ : F ≤ G) (_ : u ≤ T) (_ : G = u*(A+1)/(T+1)) (_ : G ≤ A) :
    (A+1)*(T-u+1) ≤ (A - (G-F+F*o/10000+F*w/10000) + 1)*(T+1) := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (_ : o ≤ 10001) (_ : u ≤ T) (_ : G = u*(A+1)/(T+1)) (_ : G ≤ A) :
    (A+1)*(T-u+1) ≤ (A - G*o/10000 + 1)*(T+1) := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (_ : u ≤ T) (_ : G = u*(A+1)/(T+1)) (_ : G < A) : (A+1)*(T-u+1) ≤ (A - (G-G/100+1) + 1)*(T+1) := by core_arith
end

/-! ### The bound of a share next to something else -/

example (A S n f : Nat) (_ : ¬S = 0) (_ : n ≤ S) (_ : S ≤ A) : S - n ≤ A - n*A/S + f := by core_arith
example (A S n f : Nat) (_ : ¬S = 0) (_ : n ≤ S) (_ : S ≤ A) (_ : f ≤ n*A/S) : S - n ≤ A - (n*A/S - f) := by core_arith
example (A S n : Nat) (_ : 0 < n) (_ : ¬S = 0) (_ : n ≤ S) (_ : S ≤ A) : S - n ≤ A - ((n*A-1)/S+1) := by core_arith
example (A S n f : Nat) (_ : ¬S = 0) (_ : n ≤ S) (_ : A ≤ S) : A - n*A/S ≤ S - n + f := by core_arith
example (p o n : Nat) (_ : ¬o = 0) (_ : p ≤ 2*o) : p + n*p/o ≤ 2*(o+n) := by core_arith
example (p o n : Nat) (_ : ¬o = 0) (_ : p ≤ 2*o) (_ : ¬n*p = 0) : p + ((n*p-1)/o+1) ≤ 2*(o+n) := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (A S n : Nat) (_ : ¬S = 0) (_ : n ≤ S) : n*A/S + S ≤ A + n := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (A S n : Nat) (_ : ¬S = 0) (_ : n ≤ S) (_ : S ≤ A) : (n*A-1)/S + 1 + S ≤ A + n := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (p o n : Nat) (_ : ¬o = 0) (_ : p ≤ 2*o) : p + n*p/o ≤ 2*o + n := by core_arith

/-! ### A difference that is zero is a comparison -/

example (n s a : Nat) (_ : n ≤ s) (_ : ¬a = 0) (_ : ¬s-n = 0) : ¬a - n*a/s = 0 := by core_arith
example (n s a : Nat) (_ : s < modulus) (_ : n ≤ s) (_ : ¬a = 0) (_ : ¬(s+modulus-n)%modulus = 0) : n*a/s < a := by core_arith
example (x y : Nat) (_ : x-y = 0) (_ : y-x = 0) : x = y := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (n s a : Nat) (_ : n ≤ s) (_ : ¬a = 0) (_ : ¬s-n = 0) : ¬a - (n*a+s-1)/s = 0 := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (x y : Nat) (_ : x-y = 0) : x = y := by core_arith

/-! ### Two opposite comparisons are an equation -/

example (n s a : Nat) (_ : ¬s = 0) (_ : n ≤ s) (_ : s ≤ n) : a ≤ n*a/s := by core_arith
example (n s a f c : Nat) (_ : ¬s = 0) (_ : n ≤ s) (_ : s ≤ n) (_ : c ≤ n*a/s) : a+f-(n*a/s-c) ≤ f+c := by core_arith
example (n h s a : Nat) (_ : ¬s = 0) (_ : n ≤ h) (_ : h ≤ s) (_ : s - n = 0) : a - h*a/s = 0 := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (n s a : Nat) (_ : ¬s = 0) (_ : n ≤ s) : a ≤ n*a/s := by core_arith

/-! ### A tenth is at most the whole -/

example (A S g : Nat) : (A+1)*(g/10*(S+1)/(A+g+1) + S+1) ≤ (A+g+1)*(S+1) := by core_arith
example (A S g : Nat) : (A+1)*(g/10*(S+1)/(A+g+1)) ≤ g*(S+1) := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (A S g : Nat) : (A+1)*(g*2*(S+1)/(A+g+1) + S+1) ≤ (A+g+1)*(S+1) := by core_arith

/-! ### The product of two stocks for each share

A trade at a rounded price of which a part of the fee leaves the stock, both ways of rounding, and who joins or leaves.
-/

example (x y v f s : Nat) (_ : 0 < v) (_ : 0 < x) (_ : f ≤ 30) (_ : 0 < y) (_ : 0 < s) :
  x*y*(s*s) ≤ (x + (v - v*f/5000)) * (y - v*((1000-f)*y)/(v*(1000-f) + 1000*x)) * (s*s) := by core_arith
example (x y o f s : Nat) (_ : 0 < o) (_ : 0 < x) (_ : f ≤ 30) (_ : o < y) (_ : 0 < s) :
  x*y*(s*s) ≤ (x + ((1000*(o*x) - 1)/((1000-f)*(y-o)) + 1)) * (y-o) * (s*s) := by core_arith
example (x y o f s : Nat) (_ : 0 < o) (_ : 0 < x) (_ : f ≤ 30) (_ : o < y) (_ : 0 < s) :
  x*y*(s*s) ≤ (x + ((1000*(o*x) - 1)/((1000-f)*(y-o)) + 1 - f*(1 + (1000*(o*x) - 1)/((1000-f)*(y-o)))/5000)) *
    (y-o) * (s*s) := by core_arith
example (x y s u : Nat) (_ : 0 < u) (_ : u < s) :
  x*y*((s-u)*(s-u)) ≤ (x - u*x/s) * (y - u*y/s) * (s*s) := by core_arith
example (x y s v : Nat) (_ : 0 < v) (_ : 0 < x) (_ : 0 < s) :
  x*y*((s + s*v/x)*(s + s*v/x)) ≤ (x + v) * (y + (v*y + x - 1)/x) * (s*s) := by core_arith
example (x y s v : Nat) (_ : 0 < v) (_ : 0 < x) (_ : 0 < s) : y*(s + s*v/x) ≤ (y + (v*y+x-1)/x)*s := by core_arith
-- ten times as much of the fee leaves
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (x y v f s : Nat) (_ : 0 < v) (_ : 0 < x) (_ : f ≤ 30) (_ : 0 < y) (_ : 0 < s) :
  x*y*(s*s) ≤ (x + (v - v*f/500)) * (y - v*((1000-f)*y)/(v*(1000-f) + 1000*x)) * (s*s) := by core_arith
-- the trade pays out one more
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (x y v f s : Nat) (_ : 0 < v) (_ : 0 < x) (_ : f ≤ 30) (_ : 0 < y) (_ : 0 < s) :
  x*y*(s*s) ≤ (x + (v - v*f/5000)) * (y - (v*((1000-f)*y)/(v*(1000-f) + 1000*x) + 1)) * (s*s) := by core_arith
-- the price is rounded down
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (x y o f s : Nat) (_ : 0 < o) (_ : 0 < x) (_ : f ≤ 30) (_ : o < y) (_ : 0 < s) :
  x*y*(s*s) ≤ (x + ((1000*(o*x) - 1)/((1000-f)*(y-o)) - f*((1000*(o*x) - 1)/((1000-f)*(y-o)))/5000)) *
    (y-o) * (s*s) := by core_arith
-- one of the two parts is rounded up
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (x y s u : Nat) (_ : 0 < u) (_ : u < s) :
  x*y*((s-u)*(s-u)) ≤ (x - (u*x/s + 1)) * (y - u*y/s) * (s*s) := by core_arith
-- who joins pays the second stock rounded down
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (x y s v : Nat) (_ : 0 < v) (_ : 0 < x) (_ : 0 < s) :
  x*y*((s + s*v/x)*(s + s*v/x)) ≤ (x + v) * (y + v*y/x) * (s*s) := by core_arith

/-! ### More stocks, and stocks that count more than once

Who joins or leaves moves all stocks in one ratio: then each of them alone decides, for any sum of products of one degree.
-/

-- three stocks, join
example (x y z s n : Nat) (_ : 0 < n) (_ : 0 < s) :
  x*y*z*((n+s)*(n+s)*(n+s)) ≤ (x + (s + n*x - 1)/s) * (y + (s + n*y - 1)/s) * (z + (s + n*z - 1)/s) * (s*s*s) := by core_arith
-- three stocks, leave
example (x y z s n : Nat) (_ : 0 < n) (_ : n < s) :
  x*y*z*((s-n)*(s-n)*(s-n)) ≤ (x - x*n/s) * (y - n*y/s) * (z - n*z/s) * (s*s*s) := by core_arith
-- one stock twice, add
example (m t s n : Nat) (_ : 0 < n) (_ : 0 < s) :
  m*m*t*((n+s)*(n+s)*(n+s)) ≤ ((n*m+s-1)/s + m) * ((n*m+s-1)/s + m) * ((n*t+s-1)/s + t) * (s*s*s) := by core_arith
-- one stock twice, remove
example (m t s n : Nat) (_ : 0 < n) (_ : n < s) :
  m*m*t*((s-n)*(s-n)*(s-n)) ≤ (m - m*n/s) * (m - m*n/s) * (t - n*t/s) * (s*s*s) := by core_arith
-- fourth degree, leave
example (x y s n : Nat) (_ : 0 < n) (_ : n < s) :
  x*y*(x*x+y*y)*((s-n)*(s-n)*((s-n)*(s-n))) ≤ (x - n*x/s) * (y - n*y/s) * ((x - n*x/s)*(x - n*x/s) + (y - n*y/s)*(y - n*y/s)) * (s*s*(s*s)) := by core_arith
-- one stock twice, sell
example (m t s a f : Nat) (_ : 0 < a) (_ : 0 < m) (_ : 0 < s) (_ : f ≤ 30) (_ : 0 < t) :
  m*m*t*(s*s*s) ≤ (a+m)*(a+m)*(t - (t - ((t*(m*m) - 1)/(m*m + (2*(m*(a*(1000-f)/1000)) + a*(1000-f)/1000*(a*(1000-f)/1000))) + 1)))*(s*s*s) := by core_arith
-- one stock twice, buy
example (m t s a f : Nat) (_ : 0 < a) (_ : a < m) (_ : 0 < s) (_ : f ≤ 30) (_ : 0 < t) :
  m*m*t*(s*s*s) ≤ (m-a)*(m-a)*(t + (1000 - f + 1000*((t*(m*m)-1)/((m-a)*(m-a)) + 1 - t) - 1)/(1000-f))*(s*s*s) := by core_arith
-- one part rounded up
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (m t s n : Nat) (_ : 0 < n) (_ : n < s) :
  m*m*t*((s-n)*(s-n)*(s-n)) ≤ (m - m*n/s) * (m - m*n/s) * (t - (n*t/s+1)) * (s*s*s) := by core_arith
-- the rest rounded down
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (m t s a f : Nat) (_ : 0 < a) (_ : 0 < m) (_ : 0 < s) (_ : f ≤ 30) (_ : 0 < t) :
  m*m*t*(s*s*s) ≤ (a+m)*(a+m)*((t*(m*m) - 1)/(m*m + (2*(m*(a*(1000-f)/1000)) + a*(1000-f)/1000*(a*(1000-f)/1000))))*(s*s*s) := by core_arith
-- the fee is taken off instead of added
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (m t s a f : Nat) (_ : 0 < a) (_ : a < m) (_ : 0 < s) (_ : f ≤ 30) (_ : 0 < t) :
  m*m*t*(s*s*s) ≤ (m-a)*(m-a)*(t + ((1000 - f)*((t*(m*m)-1)/((m-a)*(m-a)) + 1 - t))/1000)*(s*s*s) := by core_arith

/-! ### The number after a search

A pool searches for the least stock that still reaches its level, for what the fee leaves of an amount. The whole amount comes in.
-/

-- the whole trade
example (x y w a f s : Nat) (_ : f ≤ 1000) (_ : 0 < a) (_ : 0 < x) (_ : 1 + w < y)
    (_ : Top (Convex.Below {p := [1,(x + a*(1000000-f)/1000000)*(x + a*(1000000-f)/1000000)*(x + a*(1000000-f)/1000000),0,x + a*(1000000-f)/1000000], c := x*y*(y*y+x*x)}) w) :
  x*y*(x*x+y*y)*(s*s*s*s) ≤ (a+x)*(y-(y-(1+w)))*((a+x)*(a+x)+(y-(y-(1+w)))*(y-(y-(1+w))))*(s*s*s*s) := by core_arith
-- the same without the two differences
example (x y w a f s : Nat) (_ : f ≤ 1000) (_ : 0 < a) (_ : 0 < x) (_ : 1 + w < y)
    (_ : Top (Convex.Below {p := [1,(x + a*(1000000-f)/1000000)*(x + a*(1000000-f)/1000000)*(x + a*(1000000-f)/1000000),0,x + a*(1000000-f)/1000000], c := x*y*(y*y+x*x)}) w) :
  x*y*(x*x+y*y)*(s*s*s*s) ≤ (a+x)*(1+w)*((a+x)*(a+x)+(1+w)*(1+w))*(s*s*s*s) := by core_arith
-- without a fee
example (x y w a : Nat) (_ : 1 + w < y)
    (_ : Top (Convex.Below {p := [1,(x + a)*(x + a)*(x + a),0,x + a], c := x*y*(y*y+x*x)}) w) :
  x*y*(x*x+y*y) ≤ (a+x)*(1+w)*((a+x)*(a+x)+(1+w)*(1+w)) := by core_arith
-- false: the result itself is not enough
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (x y w a : Nat) (_ : 1 + w < y)
    (_ : Top (Convex.Below {p := [1,(x + a)*(x + a)*(x + a),0,x + a], c := x*y*(y*y+x*x)}) w) :
  x*y*(x*x+y*y) ≤ (a+x)*w*((a+x)*(a+x)+w*w) := by core_arith

/-! Where a solver starts: the fourth power of a share against a product with it. The share is small because the pool that
it is taken from is bounded, and no fact says that number. The other bounds of the same factors are greater and prove nothing.
The order in which the code multiplies says nothing about the proof. -/

example (t b w x y z q : Nat) (_ : t < 2^256) (_ : b < t) (_ : w ≤ 2^112) (_ : x ≤ 10^30) (_ : y ≤ 10^30) (_ : z ≤ 1000000)
    (_ : ¬x = 0) (_ : ¬y = 0) (_ : 0 < z) (hq : q = (w*(t-b) + (t-b) - 1)/t) :
    81*(z*(x*y))*(1+q)*2^224 + (1+q)*((1+q)*((1+q)*(1+q))) <
      1 + 2^224*(27*(x*y)*(1+(q+(3*(z*x)+3*(z*y)))) + 2^224*(81*(z*(x*y)))) := by core_arith
example (x w z t y b q : Nat) (_ : t < 2^256) (_ : b < t) (_ : w ≤ 2^112) (_ : x ≤ 10^30) (_ : y ≤ 10^30) (_ : z ≤ 1000000)
    (_ : ¬x = 0) (_ : ¬y = 0) (_ : 0 < z) (hq : q = ((t-b)*w + (t-b) - 1)/t) :
    81*(y*(z*x))*(1+q)*2^224 + (1+q)*((1+q)*((1+q)*(1+q))) <
      1 + 2^224*(27*(y*x)*(1+(3*(y*z)+(q+3*(z*x)))) + 2^224*(81*(x*(y*z)))) := by core_arith

/-! ### What a share of a pot is worth, with debts that grow

The debts are `d` parts at the index `i`. A loan of `a` adds parts rounded up at the index of now, a repayment removes parts
rounded down. `s` is the number of shares. -/

-- borrow
example (c d a i r t s : Nat) (_ : a ≤ c) (_ : 0 < i) :
  (c*1000000000000000000 + d*i + 1000000000000000000)*(s+1) ≤ ((c-a)*1000000000000000000 + (d + (1000000000000000000*a + (i + i*(r*t)/315360000000) - 1)/(i + i*(r*t)/315360000000))*(i*(r*t)/315360000000 + i) + 1000000000000000000)*(s+1) := by core_arith
-- borrow at the top
example (c d a i r t s : Nat) (_ : a ≤ c) (_ : 0 < i) (_ : i ≤ 4294967296000000000000000000) :
  (c*1000000000000000000 + d*i + 1000000000000000000)*(s+1) ≤ ((c-a)*1000000000000000000 + (d + (a*1000000000000000000 + 4294967295999999999999999999)/4294967296000000000000000000)*4294967296000000000000000000 + 1000000000000000000)*(s+1) := by core_arith
-- repay
example (c d a i r t s : Nat) (_ : 1000000000000000000*a/(i + i*(r*t)/315360000000) ≤ d) (_ : 0 < i) :
  (c*1000000000000000000 + d*i + 1000000000000000000)*(s+1) ≤ ((a+c)*1000000000000000000 + (d - 1000000000000000000*a/(i + i*(r*t)/315360000000))*(i*(r*t)/315360000000 + i) + 1000000000000000000)*(s+1) := by core_arith
-- repay at the top
example (c d a i r t s : Nat) (_ : a*1000000000000000000/4294967296000000000000000000 ≤ d) (_ : 0 < i) (_ : i ≤ 4294967296000000000000000000) :
  (c*1000000000000000000 + d*i + 1000000000000000000)*(s+1) ≤ ((a+c)*1000000000000000000 + (d - a*1000000000000000000/4294967296000000000000000000)*4294967296000000000000000000 + 1000000000000000000)*(s+1) := by core_arith
-- liquidate
example (c d a i r t s : Nat) (_ : a ≤ d) (_ : 0 < i) :
  (c*1000000000000000000 + d*i + 1000000000000000000)*(s+1) ≤ (((999999999999999999 + (a*i + a*(i*(r*t)/315360000000)))/1000000000000000000 + c)*1000000000000000000 + (d-a)*(i*(r*t)/315360000000 + i) + 1000000000000000000)*(s+1) := by core_arith
-- liquidate at the top
example (c d a i r t s : Nat) (_ : a ≤ d) (_ : 0 < i) (_ : i ≤ 4294967296000000000000000000) :
  (c*1000000000000000000 + d*i + 1000000000000000000)*(s+1) ≤ (((a*4294967296000000000000000000 + 999999999999999999)/1000000000000000000 + c)*1000000000000000000 + (d-a)*4294967296000000000000000000 + 1000000000000000000)*(s+1) := by core_arith
-- the same large constant on both sides: the kernel must not compare `u+(k-k)` with `u` part by part
example (c d a i j : Nat) (_ : a ≤ c) (_ : 0 < i) (_ : i ≤ j) :
  c*1000000000000000000 + d*i + 1000000000000000000 ≤ (c-a)*1000000000000000000 + (d + (1000000000000000000*a + j - 1)/j)*j + 1000000000000000000 := by core_arith
-- false: a loan with parts rounded down
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (c d a i s : Nat) (_ : a ≤ c) (_ : 0 < i) :
  (c*1000 + d*i + 1000)*(s+1) ≤ ((c-a)*1000 + (d + 1000*a/i)*i + 1000)*(s+1) := by core_arith

/-! ### A divisor with two differences, in either order -/

example (n x y f g q : Nat) (_ : f < x) (_ : g < y) (_ : q = n/((x-f)*(y-g))) (_ : n/((y-g)*(x-f)) ≤ 100) : q ≤ 100 := by core_arith
example (n x y f g q m : Nat) (_ : f < x) (_ : g < y) (_ : q = n/((x-f)*(y-g))) (_ : n/((y-g)*(x-f)) + m < modulus) : q + m < modulus := by core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (n x y f g q : Nat) (_ : f < x) (_ : g < y) (_ : q = n/((x-f)*(y-g))) (_ : n/((y-g)*(x-f)) ≤ 100) : q ≤ 99 := by core_arith

/-! ### A quotient by a difference that would need more than one word -/

-- the terms of the divisor in two orders
example (n s a r u value : Nat) (_ : n < modulus) (_ : s < modulus) (_ : u + a*10^27 < modulus) (_ : r*10^27 ≤ u + a*10^27)
  (_ : ¬ u + a*10^27 = r*10^27) (_ : modulus*modulus*(10^27*a+u-10^27*r) ≤ 10^27*(s*n) + 10^27*n ∨ 10^27*a+u-10^27*r ≤ 10^27*n*(1+s)/modulus)
  (_ : value = n*10^27*(s+1)/(a*10^27+u-r*10^27)) (_ : value < modulus) : False := by core_arith
-- a cap as a factor in the divisor
example (n s a r u x w value : Nat) (_ : n < modulus) (_ : s < modulus) (_ : u ≤ 10^30) (_ : x < modulus)
  (_ : (10^27*a + u * if 10^33 < x then 10^33 else x) ≤ modulus-1-10^27) (_ : r*10^27 ≤ modulus-1)
  (_ : r*10^27 ≤ (a*10^27 + u * if 10^33 < x then 10^33 else x) + 10^27) (_ : ¬10^27 + (10^27*a + u * if 10^33 < x then 10^33 else x) = r*10^27)
  (_ : modulus*modulus*(10^27 + (10^27*a + u * if 10^33 < x then 10^33 else x) - 10^27*r) ≤ 10^27*(s*n) + 10^27*n ∨ 10^27 + (10^27*a + u * if 10^33 < x then 10^33 else x) - 10^27*r ≤ 10^27*n*(1+s)/modulus)
  (_ : w = if 10^33 < x then 10^33 else x) (_ : ¬a*10^27 + u*w + 10^27 - r*10^27 = 0) (_ : value = n*10^27*(s+1)/(a*10^27+u*w+10^27-r*10^27))
  (_ : ¬value = 0) (_ : value < modulus) : False := by core_arith
-- another fact changes the order of the factors in the divisor
example (n s a r x u value : Nat) (_ : n ≤ modulus-1) (_ : s ≤ modulus-1) (_ : a ≤ modulus-1) (_ : r ≤ modulus-1) (_ : x ≤ 2^64-1) (_ : u ≤ 2^128-1)
  (_ : 10^27*a + x*u ≤ modulus-1-10^27) (_ : r*10^27 ≤ modulus-1) (_ : r*10^27 ≤ a*10^27+u*x+10^27) (_ : ¬a*10^27+u*x+10^27 = r*10^27)
  (_ : 1 ≤ (a*10^27 + u*x + 10^27 - r*10^27))
  (_ : (10^27*(s*n) + 10^27*n)/((modulus*modulus)*(10^27 + (10^27*a + x*u) - 10^27*r))*(a*10^27 + u*x + 10^27 - r*10^27) ≤ modulus-1)
  (_ : (modulus*modulus)*(10^27 + (10^27*a + x*u) - 10^27*r) ≤ (10^27*(s*n) + 10^27*n) ∨ (10^27 + (10^27*a + x*u) - 10^27*r) ≤ 10^27*n*(1+s)/modulus)
  (_ : ¬modulus ≤ a*10^27+u*x) (_ : ¬(a*10^27 + u*x + 10^27 - r*10^27) = 0) (_ : value = n*10^27*(s+1)/(a*10^27 + u*x + 10^27 - r*10^27))
  (_ : ¬value = 0) (_ : value < modulus) : False := by core_arith
-- without the fact that the divisor is not zero
/-- error: core_arith: -/
#guard_msgs (error, substring := true) in
example (n s a r u : Nat) (_ : r ≤ u + a) (_ : a+u-r ≤ n*(1+s)/modulus) (_ : n*(s+1)/(a+u-r) < modulus) : False := by core_arith

/-! The same for a gain that is a product, such as interest from an index, where the rate comes back as a factor. The
gain itself does not occur in the goal, only its product with the shares, and with a difference only the two parts. -/
example (W g T : Nat) : W*(3*(g/30)*T/(W+g)) ≤ g*T := by core_arith
example (i S u x y : Nat) (_ : x ≤ y) :
    (i+u*x+1)*(1000000000000000000000000000*(u*(y-x)/10000000000000000000000000000)*(S+1)/(i+u*y+1)+S+1) ≤ (i+u*y+1)*(S+1) := by core_arith
example (S u x : Nat) (_ : x ≤ 1000000000000000000000000000000000) :
    (u*x+1000000000000000000000000000)*(1000000000000000000000000000*(u*(1000000000000000000000000000000000-x)/10000000000000000000000000000)*(S+1)/(u*1000000000000000000000000000000000+1000000000000000000000000000)+S+1) ≤ (u*1000000000000000000000000000000000+1000000000000000000000000000)*(S+1) := by
  core_arith
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (i S u x y : Nat) (_ : x ≤ y) : (i+u*x+1)*(2*(u*(y-x))*(S+1)/(i+u*y+1)+S+1) ≤ (i+u*y+1)*(S+1) := by core_arith

/-! ### A common index

Each person's part stays below what the index gives. The index grows, and that has to be shown from what is there to share.
-/

example (c k p T N : Nat) (_ : 0 < T) (_ : T*p ≤ N) (_ : c ≤ k*p) : c ≤ k*(N/T) := by core_arith
-- the greatest index, as a search says it
example (c k p q T N : Nat) (_ : 0 < T) (_ : T*p ≤ N) (_ : c ≤ k*p) (_ : q*T ≤ N) (_ : N < (q+1)*T) : c ≤ k*q := by core_arith
-- the index has a limit
example (c k p l T N : Nat) (_ : 0 < T) (_ : T*p ≤ N) (_ : p ≤ l) (_ : c ≤ k*p) : c ≤ k*(if l < N/T then l else N/T) := by core_arith
-- the part is an amount in smaller units
example (c k p T N : Nat) (_ : 0 < T) (_ : T*p ≤ N) (_ : c*1000 < p*k) : c*1000 < k*(N/T) := by core_arith
-- one unit too few to share
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (c k p T N : Nat) (_ : 0 < T) (_ : T*p ≤ N+1) (_ : c ≤ k*p) : c ≤ k*(N/T) := by core_arith
-- the known bound has another factor
/-- error: core_arith: the condition is false for -/
#guard_msgs (error, substring := true) in
example (c k l p T N : Nat) (_ : 0 < T) (_ : T*p ≤ N) (_ : c ≤ l*p) : c ≤ k*(N/T) := by core_arith

end Hence.Core.Tactic.Tests
