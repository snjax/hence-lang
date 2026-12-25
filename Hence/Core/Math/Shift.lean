import Hence.Core.Math.Wide

/-! The bit length of a word from a ladder of comparisons, and the shift of a long number by it. -/
namespace Hence.Core.Math.Shift
open EVM

/-- One step of the ladder. It compares with `2^(2^j)` and goes on with the upper half or with all of `x`. -/
theorem climb {j x g y : Nat} (hj : j < 8) (lt : x < 2^(2^(j+1)))
    (hg : g = flag (2^(2^j)-1 < x) <<< j % modulus) (hy : y = x >>> g) (pos : 0 < x) :
    0 < y ∧ y < 2^(2^j) ∧ g ||| y.log2 = x.log2 := by
  have two := Nat.two_pow_pos (2^j)
  have small : 2^j < modulus := Nat.lt_trans (Nat.pow_lt_pow_right (by decide) hj) (by decide)
  rw [Nat.shiftLeft_eq] at hg
  by_cases c : 2^(2^j)-1 < x
  · rw [flag,ite_eq_left c,Nat.one_mul,Nat.mod_eq_of_lt small] at hg
    subst hg
    rw [Nat.shiftRight_eq_div_pow] at hy
    have half : y < 2^(2^j) := by
      rw [hy,Nat.div_lt_iff_lt_mul two,← Nat.pow_add,← Nat.two_mul,← Nat.pow_succ']; exact lt
    have some_ : 0 < y := by rw [hy]; exact Nat.div_pos (by omega) two
    refine ⟨some_,half,?_⟩
    have low : y.log2 < 2^j := (Nat.log2_lt (by omega)).mpr half
    have := Nat.two_pow_add_eq_or_of_lt low 1
    rw [Nat.mul_one] at this
    rw [← this]
    refine ((Nat.log2_eq_iff (by omega)).mpr ⟨?_,?_⟩).symm
    · have := Nat.mul_le_mul_left (2^(2^j)) (Nat.log2_self_le (n := y) (by omega))
      rw [Nat.pow_add]
      refine Nat.le_trans this ?_
      rw [hy]; exact Nat.mul_div_le _ _
    · have a := Nat.lt_log2_self (n := y)
      have b := Nat.lt_mul_div_succ x two
      rw [← hy] at b
      refine Nat.lt_of_lt_of_le b ?_
      rw [Nat.add_assoc,Nat.pow_add]
      exact Nat.mul_le_mul_left _ a
  · rw [flag,ite_eq_right c,Nat.zero_mul,Nat.zero_mod] at hg
    subst hg
    rw [Nat.shiftRight_zero] at hy
    subst hy
    exact ⟨pos,by omega,Nat.zero_or _⟩

/-- From the rung with `2^(2^j)` on, the ladder adds the bits of `y` to those in `a`. -/
def Climbs (j o a y : Nat) : Prop := 0 < y → y < 2^(2^j) → o = a ||| y.log2

/-- The whole ladder gives the place of the highest bit. -/
def Climbed (j o x : Nat) : Prop := 0 < x → x < 2^(2^j) → o = x.log2

theorem last {x : Nat} (pos : 0 < x) (lt : x < 2^(2^1)) : flag (1 < x) = x.log2 := by
  have : x = 1 ∨ x = 2 ∨ x = 3 := by omega
  rcases this with h | h | h <;> subst h <;> decide

theorem rung_only {o x : Nat} (ho : o = flag (1 < x)) : Climbed 1 o x := fun pos lt => ho.trans (last pos lt)

theorem rung_last {o a f y : Nat} (hf : f = flag (1 < y)) (ho : o = a ||| f) : Climbs 1 o a y :=
  fun pos lt => by rw [ho,hf,last pos lt]

theorem rung {j K o a a' g f x y : Nat} (low : j < 8) (top : 2^(2^j) = K+1) (rest : Climbs j o a y)
    (hf : f = flag (K < x)) (hg : g = f <<< j % modulus) (hy : y = x >>> g) (ha : a = a' ||| g) :
    Climbs (j+1) o a' x := fun pos lt => by
  have hK : K = 2^(2^j)-1 := by omega
  obtain ⟨p,l,e⟩ := climb low lt (by rw [hg,hf,hK]) hy pos
  rw [rest p l,ha,Nat.or_assoc,e]

theorem rung_first {j K o g f x y : Nat} (low : j < 8) (top : 2^(2^j) = K+1) (rest : Climbs j o g y)
    (hf : f = flag (K < x)) (hg : g = f <<< j % modulus) (hy : y = x >>> g) :
    Climbed (j+1) o x := fun pos lt => by
  have hK : K = 2^(2^j)-1 := by omega
  obtain ⟨p,l,e⟩ := climb low lt (by rw [hg,hf,hK]) hy pos
  rw [rest p l,e]

/-- The rungs above are not there: the word is known to be too small for them. -/
theorem rung_low {j o x : Nat} (rest : Climbs j o 0 x) : Climbed j o x := fun pos lt => (rest pos lt).trans (Nat.zero_or _)

variable {P k s : Nat}

/-- Two neighbouring words, shifted by an unknown distance. -/
theorem pair {hi lo n u w : Nat} (hP : P = 2^k) (hs : s = k) (hk : k ≤ 256) (hn : n = (modulus+256-s)%modulus)
    (hu : u = if n < 256 then (hi <<< n)%modulus else 0) (hw : w = u ||| lo >>> s) (hl : lo < modulus) :
    w = (hi*modulus+lo)/P%modulus := by
  subst hP hs
  have n_ : n = 256-s := by
    rw [hn,show modulus+256-s = 256-s+modulus by omega,Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide))
  subst n_
  have cut : modulus = 2^s*2^(256-s) := by rw [← Nat.pow_add,Nat.add_sub_cancel' hk]
  have two := Nat.two_pow_pos s
  have low : lo/2^s < 2^(256-s) := by rw [Nat.div_lt_iff_lt_mul two,Nat.mul_comm,← cut]; exact hl
  have whole : (hi*modulus+lo)/2^s = 2^(256-s)*hi+lo/2^s := by
    rw [show hi*modulus = 2^s*(2^(256-s)*hi) by rw [cut]; grind,Nat.mul_add_div two]
  rw [hw,hu,whole,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  by_cases c : 256-s < 256
  · rw [ite_eq_left c,Nat.mul_comm hi]
    have parts : 2^(256-s)*hi%modulus = 2^(256-s)*(hi%2^s) := by
      rw [cut,Nat.mul_comm (2^s),Nat.mul_mod_mul_left]
    rw [parts,← Nat.two_pow_add_eq_or_of_lt low]
    have : 2^(256-s)*hi = 2^(256-s)*(hi%2^s)+modulus*(hi/2^s) := by
      have := Nat.mod_add_div hi (2^s)
      calc 2^(256-s)*hi = 2^(256-s)*(hi%2^s+2^s*(hi/2^s)) := by rw [this]
        _ = _ := by rw [cut]; grind
    rw [this,show ∀ a b c : Nat, a+b+c = a+c+b by omega,Nat.add_mul_mod_self_left]
    refine (Nat.mod_eq_of_lt ?_).symm
    have := Nat.mul_le_mul_left (2^(256-s)) (Nat.succ_le_of_lt (Nat.mod_lt hi two))
    rw [Nat.mul_succ,Nat.mul_comm _ (2^s),← cut] at this
    omega
  · have : s = 0 := by omega
    subst this
    rw [ite_eq_right c,Nat.zero_or]
    simp only [Nat.pow_zero,Nat.div_one,Nat.sub_zero]
    rw [show (2:Nat)^256 = modulus from rfl,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hl]

/-- The top word. -/
theorem top {hi w : Nat} (hP : P = 2^k) (hs : s = k) (hw : w = hi >>> s) : w = hi/P := by
  subst hP hs; rw [hw,Nat.shiftRight_eq_div_pow]

/-- A pair in the middle of the number `N`. -/
theorem word {N h l i w : Nat} (hP : P = 2^k) (hk : k ≤ 256) (hw : w = (h*modulus+l)/P%modulus)
    (hN : N/modulus^i%modulus^2 = h*modulus+l) : w = N/P/modulus^i%modulus := by
  subst hP
  rw [hw,← hN,Nat.div_div_eq_div_mul,Nat.mul_comm (2^k),← Nat.div_div_eq_div_mul]
  have cut : modulus = 2^k*2^(256-k) := by rw [← Nat.pow_add,Nat.add_sub_cancel' hk]
  generalize N/modulus^i = Y
  rw [show modulus^2 = 2^k*(2^(256-k)*modulus) by rw [Nat.pow_two,← Nat.mul_assoc,← cut],
    Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left _ _)

/-- What the code knows after the ladder: `P` is the power of two above `x`, and `s` its exponent. -/
structure Length (x s P : Nat) : Prop where
  two : 2 ≤ P
  above : x < P
  near : P ≤ 2*x
  power : ∃ k, P = 2^k ∧ s = k ∧ k ≤ 256

theorem length {j x o s : Nat} (climbed : Climbed j o x) (hs : s = (1+o)%modulus) (pos : 0 < x) (lt : x < 2^(2^j))
    (small : j ≤ 8) : Length x s (2^(x.log2+1)) := by
  have ho := climbed pos lt
  subst ho
  have word : x < 2^256 := Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) small))
  have k : x.log2 < 256 := (Nat.log2_lt (by omega)).mpr word
  have two := Nat.two_pow_pos x.log2
  refine ⟨?_,Nat.lt_log2_self,?_,x.log2+1,rfl,?_,k⟩
  · rw [Nat.pow_succ]; omega
  · rw [Nat.pow_succ,Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega))
  · rw [hs,Nat.add_comm]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt k (by decide))

/-- A word below 2, such as a carry. The code has no ladder then and shifts by 1. -/
theorem Length.carry {x : Nat} (pos : 0 < x) (lt : x < 2) : Length x 1 2 := ⟨by decide,lt,by omega,1,rfl,rfl,by decide⟩

namespace Length
variable {x : Nat} (L : Length x s P)
include L

/-- Two neighbouring words of `N` in the code for a shift. -/
theorem words {hi lo n u v w : Nat} (hn : n = (modulus+256-s)%modulus)
    (hu : u = if n < 256 then (hi <<< n)%modulus else 0) (hv : v = lo >>> s) (hw : w = u ||| v) (hl : lo < modulus) :
    w = (hi*modulus+lo)/P%modulus :=
  let ⟨_,hP,hs,hk⟩ := L.power; pair hP hs hk hn hu (hv ▸ hw) hl

theorem middle {N h l i w : Nat} (hw : w = (h*modulus+l)/P%modulus) (hN : N/modulus^i%modulus^2 = h*modulus+l) :
    w = N/P/modulus^i%modulus :=
  let ⟨_,hP,_,hk⟩ := L.power; word hP hk hw hN

theorem first {N h l w : Nat} (hw : w = (h*modulus+l)/P%modulus) (hN : N%modulus^2 = h*modulus+l) :
    w = N/P%modulus := by
  have := L.middle (i := 0) hw (by rwa [Nat.pow_zero,Nat.div_one])
  rwa [Nat.pow_zero,Nat.div_one] at this

theorem highest {N K h w : Nat} (hw : w = h >>> s) (hN : N/K = h) : w = N/P/K := by
  let ⟨_,hP,hs,_⟩ := L.power
  rw [top hP hs hw,← hN,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm]

theorem half {N K : Nat} (h : N < 2*K) : N/P < K := by
  have := L.two
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  exact Nat.lt_of_lt_of_le h (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ this)

/-- The number whose high word is `x` becomes one word with its highest bit set. -/
theorem lead {N : Nat} (high : x*modulus ≤ N) : 2^255 ≤ N/P := by
  have := L.two
  rw [Nat.le_div_iff_mul_le (by omega)]
  refine Nat.le_trans ?_ high
  rw [show modulus = 2^255*2 from rfl,Nat.mul_comm x,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ L.near
theorem fits {N : Nat} (high : N < (x+1)*modulus) : N/P < modulus := by
  have := L.two
  rw [Nat.div_lt_iff_lt_mul (by omega),Nat.mul_comm]
  exact Nat.lt_of_lt_of_le high (Nat.mul_le_mul_right _ L.above)

end Length
end Hence.Core.Math.Shift
