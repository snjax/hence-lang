import Hence.EVM.Wide

/-! Arithmetic rules for the Auto compiler's double-width division block.
All machine operations use the modulus only here. No input bound other
than the widths of actual stack operands is needed for the division. -/
namespace Hence.IR.Auto.FullMath
open EVM

private theorem lowBit {d n : Nat} (pos : 0 < d) (lt : d < 2^n) :
    ∃ t v, d &&& (2^n-d) = t ∧ 0 < t ∧ t ∣ 2^n ∧ d = t*v ∧ v%2 = 1 := by
  induction n generalizing d with
  | zero => simp at lt; omega
  | succ n ih =>
    rw [Nat.pow_succ] at lt ⊢
    have part := Nat.and_div_two (a := d) (b := 2^n*2-d)
    by_cases odd : d%2 = 1
    · refine ⟨1,d,?_,by decide,Nat.one_dvd _,by simp,odd⟩
      have eq : (2^n*2-d)/2 = 2^n - (d/2 + 1) := by omega
      rw [eq] at part
      have zero : d/2 &&& (2^n-(d/2+1)) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and,Nat.testBit_two_pow_sub_succ (by omega : d/2 < 2^n)]
        cases (d/2).testBit i <;> simp
      have := Nat.and_mod_two_eq_one.mpr ⟨odd,show (2^n*2-d)%2 = 1 by omega⟩
      omega
    · obtain ⟨t,v,eq,hp,hd,split,hv⟩ := ih (d := d/2) (by omega) (by omega)
      refine ⟨t*2,v,?_,by omega,Nat.mul_dvd_mul_right hd _,?_,hv⟩
      · rw [show (2^n*2-d)/2 = 2^n-d/2 by omega,eq] at part
        have := mt (Nat.and_mod_two_eq_one (a := d) (b := 2^n*2-d)).mp (fun h => odd h.1)
        omega
      · rw [Nat.mul_right_comm, ← split]
        omega

def liftInv (v a : Nat) := (a * ((2 + modulus - v*a%modulus)%modulus)) % modulus

private theorem liftCorrect {v a k : Nat} (bound : k+k ≤ 256)
    (prev : v*a % 2^k = 1) : v * liftInv v a % 2^(k+k) = 1 := by
  let b := 2^k
  let u := v*a%modulus
  have hu : u < modulus := Nat.mod_lt _ (by decide)
  have reduced : u % b = 1 :=
    (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show k ≤ 256 by omega))).trans prev
  have hb : 1 < b := reduced ▸ Nat.mod_lt u (Nat.two_pow_pos k)
  have hk : b*b ∣ modulus := by
    rw [← Nat.pow_add]
    exact Nat.pow_dvd_pow 2 bound
  have step : (v * liftInv v a) % modulus = (u*(2+modulus-u)) % modulus := by
    unfold liftInv
    rw [Nat.mul_mod_mod,← Nat.mul_assoc,Nat.mul_mod_mod]
    exact (Nat.mod_mul_mod _ _ _).symm
  rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 bound),step,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 bound),Nat.pow_add]
  have rep := Nat.mod_add_div u b
  rw [reduced] at rep
  have ident : u*(2+modulus-u) + b*b*((u/b)*(u/b)) = 1 + modulus*u := by
    have h : (2+modulus-u) + u = 2+modulus := by omega
    grind
  have modEq := congrArg (· % (b*b)) ident
  rw [Nat.add_mul_mod_self_left,← Nat.mod_mod_of_dvd (1+modulus*u) hk,
      Nat.add_mul_mod_self_left,Nat.mod_mod_of_dvd _ hk,
      Nat.mod_eq_of_lt (show 1 < b*b from Nat.lt_of_lt_of_le hb (Nat.le_mul_of_pos_right _ (by omega)))] at modEq
  exact modEq

def inverse (v : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => liftInv v (inverse v n)

theorem inverseCorrect (v : Nat) (odd : v%2 = 1) : v * inverse v 8 % modulus = 1 := by
  have init : v * inverse v 0 % 2^1 = 1 := by simpa [inverse]
  suffices ∀ j, j ≤ 8 → v * inverse v j % 2^(2^j) = 1 from this 8 (by decide)
  intro j
  induction j with
  | zero => exact fun _ => init
  | succ j ih =>
    intro bound
    rw [inverse,Nat.pow_succ,Nat.mul_two]
    apply liftCorrect _ (ih (by omega))
    rw [← Nat.mul_two,← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) bound

def twos (d : Nat) := d &&& ((0+modulus-d)%modulus)
def base (h l t : Nat) :=
  (l/t + (h*((((modulus-1)/t)+1)%modulus))%modulus)%modulus

private theorem baseCorrect (h l t n : Nat)
    (hp : 0 < t) (hd : t ∣ modulus) (eq : n = l + h*modulus) :
    base h l t = n/t % modulus := by
  have times := Nat.div_mul_cancel hd
  have big : 0 < modulus/t := Nat.pos_of_ne_zero fun z => by rw [z] at times; simp [modulus] at times
  have adjust : (modulus-1)/t + 1 = modulus/t := by
    have e : modulus = (modulus/t-1)*t + t := by
      rw [Nat.sub_mul,Nat.one_mul,times]
      exact (Nat.sub_add_cancel (Nat.le_of_dvd (by decide) hd)).symm
    have eq' : modulus-1 = (t-1) + (modulus/t-1)*t := by omega
    rw [eq',Nat.add_mul_div_right _ _ hp,Nat.div_eq_of_lt (by omega : t-1 < t)]
    omega
  unfold base
  rw [Nat.mul_mod_mod,Nat.add_mod_mod,adjust,eq]
  congr 1
  have e : h*modulus = h*(modulus/t)*t := by rw [Nat.mul_assoc,times]
  rw [e,Nat.add_mul_div_right _ _ hp]

def quot (h l r d : Nat) :=
  let t := twos d
  let hi := (h+modulus-flag (l < r))%modulus
  let lo := (l+modulus-r)%modulus
  (base hi lo t * inverse (d/t) 8)%modulus

theorem quotCorrect {x y d : Nat} (hx : x < modulus) (hy : y < modulus)
    (hd : d < modulus) (pos : 0 < d) :
    quot (Wide.high x y) (x*y%modulus) (x*y%d) d = (x*y/d)%modulus := by
  let n := x*y
  let h := Wide.high x y
  let l := n%modulus
  let r := n%d
  let lo := (l+modulus-r)%modulus
  let hi := (h+modulus-flag (l < r))%modulus
  have hp : 0 < modulus := by decide
  have hlt : h < modulus := by
    unfold h Wide.high
    exact Nat.mod_lt _ hp
  have split : l + modulus*h = n := Wide.product hx hy
  have narrow : r < modulus := Nat.lt_trans (Nat.mod_lt _ pos) hd
  have le : r ≤ n := Nat.mod_le _ _
  have ll : l < modulus := Nat.mod_lt _ hp
  have pair : n-r = lo + hi*modulus := by
    dsimp only [lo,hi,flag]
    simp only [modulus,Nat.reducePow] at *
    split <;> omega
  obtain ⟨t,v,ht,tp,td,dv,odd⟩ := lowBit pos hd
  have tw : twos d = t := by
    unfold twos
    rw [Nat.zero_add,Nat.mod_eq_of_lt (by omega : modulus-d < modulus),ht]
  have vdef : d/t = v := by rw [dv,Nat.mul_div_cancel_left _ tp]
  have cancel : (n-r)/t = n/d * v := by
    have e : n-r = n/d*d := by
      rw [Nat.mul_comm]
      have := Nat.div_add_mod n d
      unfold r
      omega
    rw [e,Nat.mul_div_assoc _ (show t ∣ d from ⟨v,dv⟩),vdef]
  have parts := baseCorrect hi lo t (n-r) tp td pair
  change (base hi lo (twos d) * inverse (d/twos d) 8)%modulus = n/d%modulus
  rw [tw,vdef,parts,cancel,Nat.mod_mul_mod,Nat.mul_assoc,
      ← Nat.mul_mod_mod, inverseCorrect v odd,Nat.mul_one]

def rounded (n d : Nat) := n/d + flag (n%d ≠ 0)

theorem floorBand {n d : Nat} (pos : 0 < d) :
    n/d * d ≤ n ∧ n < n/d * d + d := by
  have h := Nat.lt_mul_div_succ n pos
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm d] at h
  exact ⟨Nat.div_mul_le_self n d, h⟩

theorem band {n d : Nat} (pos : 0 < d) :
    n ≤ rounded n d * d ∧ rounded n d * d < n + d := by
  have h := Nat.div_add_mod n d
  rw [Nat.mul_comm d] at h
  have := Nat.mod_lt n pos
  unfold rounded flag
  rw [Nat.add_mul]
  split <;> simp only [Nat.one_mul,Nat.zero_mul] <;> omega

theorem fits {n d : Nat} (pos : 0 < d) :
    rounded n d < modulus ↔ n ≤ (modulus-1)*d := by
  have h := band (n := n) pos
  constructor
  · intro a
    exact Nat.le_trans h.1 (Nat.mul_le_mul_right _ (by omega))
  · intro a
    suffices rounded n d * d < modulus*d from Nat.lt_of_mul_lt_mul_right this
    have e : modulus*d = (modulus-1)*d + d := by
      rw [← Nat.succ_mul]; rfl
    omega



theorem splitHigh {x y d : Nat} (hx : x < modulus) (hy : y < modulus)
    : Wide.high x y/d = (x*y/d)/modulus := by
  rw [Wide.high_eq hx hy,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul, Nat.mul_comm modulus d]

theorem roundedHigh {x y d : Nat} (hx : x < modulus) (hy : y < modulus)
    :
    (x*y/d/modulus + flag (rounded (x*y) d % modulus = 0 ∧ x*y%d ≠ 0))%modulus =
      rounded (x*y) d / modulus := by
  have b : x*y ≤ (modulus-1)*(modulus-1) := Nat.mul_le_mul (by omega) (by omega)
  have lim := Nat.le_trans (Nat.div_le_self (x*y) d) b
  unfold rounded flag
  generalize x*y/d = q at lim ⊢
  generalize x*y%d = r
  simp only [modulus,Nat.reducePow,Nat.reduceSub,Nat.reduceMul] at *
  split <;> split <;> omega

theorem scaleDown {x y d : Nat} (bound : x ≤ d) (other : y < modulus) :
    x*y ≤ (modulus-1)*d := by
  rw [Nat.mul_comm x]
  exact Nat.mul_le_mul (by omega) bound

theorem ceilLow (n d : Nat) :
    (n/d%modulus + flag (flag (n%d = 0) = 0))%modulus = rounded n d % modulus := by
  by_cases h : n%d = 0 <;> simp [rounded,flag,h,Nat.mod_add_mod]

theorem carry (q r : Nat) :
    flag (q = 0) &&& flag (flag (r = 0) = 0) = flag (q = 0 ∧ r ≠ 0) := by
  by_cases h : q = 0 <;> by_cases g : r = 0 <;> simp [flag,g,h]
theorem boundedHigh {x y d : Nat} (hx : x < modulus) (hy : y < modulus) :
    rounded (x*y) d / modulus < modulus := by
  rw [← roundedHigh hx hy]
  exact Nat.mod_lt _ (by decide)

theorem floorHigh {x y d : Nat} (hx : x < modulus) (hy : y < modulus) :
    x*y/d / modulus < modulus := by
  exact Nat.lt_of_le_of_lt (Nat.div_le_div_right (Nat.le_add_right _ _))
    (boundedHigh (d := d) hx hy)

theorem geFlag {k n h l : Nat} (lowN : n < modulus) (lowL : l < modulus) :
    flag (h > k ∨ h = k ∧ l ≥ n) = flag (k*modulus+n ≤ h*modulus+l) := by
  simp only [flag, Wide.ge lowL lowN, Nat.mul_comm modulus, Nat.add_comm n, Nat.add_comm l]

/-- On carry the true divisor exceeds every possible numerator. -/
theorem sumFloor {a b n : Nat} (ha : a < modulus) (hb : b < modulus) (hn : n < modulus) :
    (n / ((b+a)%modulus) * flag (flag (a > (b+a)%modulus) = 0)) % modulus = n / (a+b) := by
  rw [Nat.add_comm b a]
  by_cases h : a+b < modulus
  · rw [Nat.mod_eq_of_lt h]
    have hk := Nat.div_le_self n (a+b)
    simp [flag, Nat.not_lt.mpr (Nat.le_add_right a b), Nat.mod_eq_of_lt (show n/(a+b) < modulus by omega)]
  · rw [Nat.mod_eq_sub_mod (by omega : modulus ≤ a+b), Nat.mod_eq_of_lt (show a+b-modulus < modulus by omega)]
    simp [flag, show a > a+b-modulus by omega, Nat.div_eq_of_lt (show n < a+b by omega)]

theorem ceilBound (n : Nat) {d : Nat} (pos : 0 < d) : (n+d-1)/d ≤ n := by
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul pos, Nat.succ_mul]
  have := Nat.le_mul_of_pos_right n pos
  omega

theorem sumCeiling {n d : Nat} (hn : n < modulus) (pos : 0 < d) :
    (((n+modulus-flag (flag (n = 0) = 0))%modulus) / d + flag (flag (n = 0) = 0))%modulus =
    (n+d-1)/d := by
  by_cases z : n = 0
  · simp [z,flag,Nat.div_eq_of_lt (show d-1 < d by omega)]
  · have h := Nat.div_le_self (n-1) d
    simp only [flag,z,↓reduceIte, Nat.add_sub_assoc (by omega : 1 ≤ d)]
    rw [show n+modulus-1 = n-1+modulus by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (show n-1 < modulus by omega)]
    rw [Nat.mod_eq_of_lt (show (n-1)/d+1 < modulus by omega), show n+(d-1) = n-1+d by omega, Nat.add_div_right _ pos]

end Hence.IR.Auto.FullMath
