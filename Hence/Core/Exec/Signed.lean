import Hence.Core.Exec.Term

/-! Arithmetic that has no term of its own: signed division, sign extension and the remainder of a sum. Each is
written with the terms that the prover knows, so nothing behind the executor has to learn it. -/
namespace Hence.Core.Exec
open EVM

/-- A choice whose condition may be a number. -/
def W.choose (c a b : W) : W :=
  match c with
  | .lit n => if n % modulus = 0 then b else a
  | _ => .mkIte c a b

/-- One for the words from `2^255` on. -/
def W.sign (x : W) : W := .mkBin .shr (.lit 255) x
def W.minus (x : W) : W := .mkBin .sub (.lit 0) x
def W.size_ (x : W) : W := .choose x.sign x.minus x

def W.sdiv (x y : W) : W :=
  let q := .mkBin .div x.size_ y.size_
  .choose (.mkBin .xor x.sign y.sign) q.minus q

def W.smod (x y : W) : W :=
  let r := .mkBin .mod x.size_ y.size_
  .choose x.sign r.minus r

def W.sar (k x : W) : W :=
  .choose x.sign (.mkUn .not (.mkBin .shr k (.mkUn .not x))) (.mkBin .shr k x)

/-- The sum of two remainders is less than twice the modulus, but it need not fit into a word. -/
def W.addmod (x y m : W) : W :=
  let a := .mkBin .mod x m
  let b := .mkBin .mod y m
  let c := .mkBin .sub m b
  .choose (.mkBin .lt a c) (.mkBin .add a b) (.mkBin .sub a c)

def W.extend (k : Nat) (x : W) : W :=
  if k < 31 then
    let low := .mkBin .and x (.lit (256^(k+1)-1))
    .choose (.mkBin .and (.mkBin .shr (.lit (8*k+7)) x) (.lit 1)) (.mkBin .or low (.lit (modulus-256^(k+1)))) low
  else x

variable [H : Hash] {ρ : Val}

theorem W.choose_den (c a b : W) : (W.choose c a b).den ρ = if c.den ρ = 0 then b.den ρ else a.den ρ := by
  unfold choose
  split
  · rw [den]; split <;> rfl
  · exact mkIte_den ..

theorem W.sign_den {x : W} (small : x.den ρ < modulus) : x.sign.den ρ = if x.den ρ < 2^255 then 0 else 1 := by
  rw [sign,mkBin_den,den,Bin.eval,Nat.shiftRight_eq_div_pow,show 255 % modulus = 255 by decide]
  have : x.den ρ < 2^256 := small
  split <;> omega

theorem W.minus_den (x : W) : x.minus.den ρ = (modulus - x.den ρ) % modulus := by
  rw [minus,mkBin_den,den,Bin.eval,show 0 % modulus = 0 by decide,Nat.zero_add]

theorem W.size_den {x : W} (small : x.den ρ < modulus) :
    x.size_.den ρ = if x.den ρ < 2^255 then x.den ρ else modulus - x.den ρ := by
  rw [size_,choose_den,sign_den small,minus_den]
  have : modulus = 2^256 := rfl
  split
  · next h => rw [ite_eq_left rfl]
  · next h => rw [ite_eq_right (by decide),Nat.mod_eq_of_lt (by omega)]

omit H in
theorem ofSigned_nat {n : Nat} (h : n < modulus) : ofSigned n = n := by
  unfold ofSigned
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast h)]
  rfl

omit H in
theorem ofSigned_neg {n : Nat} (h : n < modulus) : ofSigned (-(n:Int)) = (modulus-n) % modulus := by
  unfold ofSigned
  have e : (-(n:Int)) % (modulus:Nat) = (((modulus-n) % modulus : Nat) : Int) := by
    rw [Int.natCast_emod,show -(n:Int) = ((modulus-n : Nat) : Int) + (-1)*(modulus:Nat) by omega,
      Int.add_mul_emod_self_right]
  rw [e]; rfl

omit H in
theorem signedWord_low {x : Nat} (h : x < 2^255) : signedWord x = x := by
  unfold signedWord; rw [ite_eq_left h]

omit H in
theorem signedWord_high {x : Nat} (h : ¬x < 2^255) (small : x < modulus) : signedWord x = -((modulus-x : Nat) : Int) := by
  unfold signedWord; rw [ite_eq_right h]; omega

theorem W.sdiv_den {x y : W} (hx : x.den ρ < modulus) (hy : y.den ρ < modulus) :
    (x.sdiv y).den ρ = signedDiv (x.den ρ) (y.den ρ) := by
  simp only [sdiv,choose_den,mkBin_den,minus_den,sign_den hx,sign_den hy,size_den hx,size_den hy]
  generalize x.den ρ = a at hx
  generalize y.den ρ = b at hy
  have big : modulus = 2^256 := rfl
  have small (u v : Nat) (h : u < modulus) : u/v < modulus := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h
  unfold signedDiv
  by_cases zero : b = 0
  · subst zero
    simp only [Bin.eval]
    by_cases s : a < 2^255 <;> simp [s]
  rw [ite_eq_right zero]
  by_cases s : a < 2^255 <;> by_cases t : b < 2^255
  · rw [signedWord_low s,signedWord_low t,← Int.ofNat_tdiv,ofSigned_nat (small _ _ hx)]
    simp [s,t,Bin.eval]
  · rw [signedWord_low s,signedWord_high t hy,Int.tdiv_neg,← Int.ofNat_tdiv,ofSigned_neg (small _ _ hx)]
    simp [s,t,Bin.eval]
  · rw [signedWord_high s hx,signedWord_low t,Int.neg_tdiv,← Int.ofNat_tdiv,ofSigned_neg (small _ _ (by omega))]
    simp [s,t,Bin.eval]
  · rw [signedWord_high s hx,signedWord_high t hy,Int.neg_tdiv,Int.tdiv_neg,Int.neg_neg,← Int.ofNat_tdiv,
      ofSigned_nat (small _ _ (by omega))]
    simp [s,t,Bin.eval]

theorem W.smod_den {x y : W} (hx : x.den ρ < modulus) (hy : y.den ρ < modulus) :
    (x.smod y).den ρ = signedMod (x.den ρ) (y.den ρ) := by
  simp only [smod,choose_den,mkBin_den,minus_den,sign_den hx,size_den hx,size_den hy]
  generalize x.den ρ = a at hx
  generalize y.den ρ = b at hy
  have big : modulus = 2^256 := rfl
  have small (u v : Nat) (h : u < modulus) : u%v < modulus := Nat.lt_of_le_of_lt (Nat.mod_le _ _) h
  unfold signedMod
  by_cases zero : b = 0
  · subst zero
    simp only [Bin.eval]
    by_cases s : a < 2^255 <;> simp [s]
  rw [ite_eq_right zero]
  have nz : modulus - b ≠ 0 := by omega
  by_cases s : a < 2^255 <;> by_cases t : b < 2^255
  · rw [signedWord_low s,signedWord_low t,← Int.ofNat_tmod,ofSigned_nat (small _ _ hx)]
    simp [s,t,Bin.eval,zero]
  · rw [signedWord_low s,signedWord_high t hy,Int.tmod_neg,← Int.ofNat_tmod,ofSigned_nat (small _ _ hx)]
    simp [s,t,Bin.eval,nz]
  · rw [signedWord_high s hx,signedWord_low t,Int.neg_tmod,← Int.ofNat_tmod,ofSigned_neg (small _ _ (by omega))]
    simp [s,t,Bin.eval,zero]
  · rw [signedWord_high s hx,signedWord_high t hy,Int.neg_tmod,Int.tmod_neg,← Int.ofNat_tmod,
      ofSigned_neg (small _ _ (by omega))]
    simp [s,t,Bin.eval,nz]

theorem W.addmod_den {x y m : W} (hm : m.den ρ < modulus) :
    (x.addmod y m).den ρ = if m.den ρ = 0 then 0 else (x.den ρ + y.den ρ) % m.den ρ := by
  simp only [addmod,choose_den,mkBin_den]
  generalize x.den ρ = a
  generalize y.den ρ = b
  generalize m.den ρ = n at hm
  by_cases zero : n = 0
  · subst zero; simp [Bin.eval,flag]
  have pos : 0 < n := by omega
  have la := Nat.mod_lt a pos
  have lb := Nat.mod_lt b pos
  simp only [Bin.eval,flag,zero,↓reduceIte]
  rw [show (a+b)%n = (a%n+b%n)%n from Nat.add_mod ..]
  generalize a % n = u at la ⊢
  generalize b % n = v at lb ⊢
  have c : (n+modulus-v)%modulus = if v = 0 then n else n-v := by
    rw [show n+modulus-v = n-v+modulus by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    split <;> omega
  rw [c]
  have total : (u+v)%n = if u+v < n then u+v else u+v-n := by
    split
    · next h => exact Nat.mod_eq_of_lt h
    · next h => rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [total]
  by_cases vz : v = 0
  · subst vz
    simp only [Nat.add_zero,↓reduceIte,la]
    simp [Nat.mod_eq_of_lt (Nat.lt_trans la hm)]
  · simp only [vz,↓reduceIte]
    by_cases h : u < n-v
    · have : u+v < n := by omega
      simp only [h,this,↓reduceIte]
      simp only [Nat.one_ne_zero,↓reduceIte]
      exact Nat.mod_eq_of_lt (by omega)
    · have : ¬u+v < n := by omega
      simp only [h,this,↓reduceIte]
      rw [show u+modulus-(n-v) = u+v-n+modulus by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

omit H in
theorem not_shift {x : Nat} (k : Nat) (h : x < modulus) :
    ofSigned (-((modulus-x : Nat) : Int) / 2^k) = modulus-1-(modulus-1-x)/2^k := by
  have pos : 0 < 2^k := Nat.two_pow_pos k
  have big : modulus = 2^256 := rfl
  have e : (-((modulus-x : Nat) : Int)) / 2^k = -(((modulus-1-x)/2^k + 1 : Nat) : Int) := by
    rw [show (2:Int)^k = ((2^k : Nat) : Int) by simp]
    have := Int.negSucc_ediv (modulus-1-x) (b := ((2^k : Nat) : Int)) (by exact_mod_cast pos)
    change _ = -(((modulus-1-x : Nat) : Int) / ((2^k : Nat) : Int) + 1) at this
    rw [show -((modulus-x : Nat) : Int) = Int.negSucc (modulus-1-x) by omega,this,Int.natCast_add,Int.natCast_ediv]
    omega
  have le : (modulus-1-x)/2^k ≤ modulus-1-x := Nat.div_le_self _ _
  rw [e]
  by_cases top : (modulus-1-x)/2^k + 1 < modulus
  · rw [ofSigned_neg top]
    generalize (modulus-1-x)/2^k = q at top le ⊢
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have : x = 0 := by omega
    have all : (modulus-1-x)/2^k + 1 = modulus := by omega
    rw [all]
    unfold ofSigned
    have : modulus-1-(modulus-1-x)/2^k = 0 := by omega
    rw [this]
    simp

theorem W.sar_den {k x : W} (hx : x.den ρ < modulus) : (k.sar x).den ρ = signedShift (k.den ρ) (x.den ρ) := by
  simp only [sar,choose_den,mkBin_den,mkUn_den,sign_den hx]
  generalize k.den ρ = k
  generalize x.den ρ = a at hx
  have big : modulus = 2^256 := rfl
  unfold signedShift
  have far (y : Nat) (hy : y < 2^255) : y >>> k = y / 2^(min k 255) := by
    rw [Nat.shiftRight_eq_div_pow]
    by_cases h : k ≤ 255
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (by omega),Nat.div_eq_of_lt hy,
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega)))]
  by_cases s : a < 2^255
  · rw [signedWord_low s]
    simp only [s,↓reduceIte,Bin.eval]
    rw [show ((a:Int) / 2^(min k 255)) = ((a / 2^(min k 255) : Nat) : Int) by simp,
      ofSigned_nat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx),far _ s]
  · rw [signedWord_high s hx,not_shift _ hx]
    simp only [s,↓reduceIte,Bin.eval,Un.eval]
    rw [ite_eq_right (by decide),far _ (by omega)]

theorem W.extend_den {k : Nat} {x : W} : (x.extend k).den ρ = extendSign k (x.den ρ) := by
  unfold extend extendSign
  split
  rotate_left
  · rfl
  next lt =>
  have pow : (256:Nat)^(k+1) = 2^(8*k+8) := by rw [show (256:Nat) = 2^8 from rfl,← Nat.pow_mul]; congr 1
  have half : 2^(8*k+8) = 2*2^(8*k+7) := by rw [show 8*k+8 = (8*k+7)+1 by omega,Nat.pow_succ]; omega
  have le : 2^(8*k+8) ≤ 2^248 := Nat.pow_le_pow_right (by decide) (by omega)
  have pos : 0 < 2^(8*k+7) := Nat.two_pow_pos _
  have big : modulus = 2^256 := rfl
  simp only [choose_den,mkBin_den,den,Bin.eval]
  rw [pow]
  generalize x.den ρ = a
  rw [Nat.mod_eq_of_lt (show 2^(8*k+8)-1 < modulus by omega),
    Nat.mod_eq_of_lt (show modulus-2^(8*k+8) < modulus by omega),
    Nat.mod_eq_of_lt (show 8*k+7 < modulus by omega),show 1 % modulus = 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,Nat.and_one_is_mod]
  have bit : a / 2^(8*k+7) % 2 = a % 2^(8*k+8) / 2^(8*k+7) := by
    rw [half,Nat.mul_comm 2,Nat.mod_mul_right_div_self]
  rw [bit]
  have low := Nat.mod_lt a (show 0 < 2^(8*k+8) by omega)
  generalize a % 2^(8*k+8) = l at low ⊢
  by_cases s : 2*l < 2^(8*k+8)
  · rw [ite_eq_left (Nat.div_eq_of_lt (by omega)),ite_eq_left s]
  · rw [ite_eq_right (fun z => by
      have := (Nat.div_eq_zero_iff_lt pos).mp z
      omega),ite_eq_right s]
    have top : modulus - 2^(8*k+8) = 2^(8*k+8) * (2^(248-8*k)-1) := by
      rw [Nat.mul_sub,← Nat.pow_add,show 8*k+8+(248-8*k) = 256 by omega,Nat.mul_one]
    rw [top,Nat.or_comm,← Nat.two_pow_add_eq_or_of_lt low,Nat.add_comm]

end Hence.Core.Exec
