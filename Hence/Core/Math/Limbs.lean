import Hence.Core.Math.Wide

/-! Numbers of any fixed width as lists of words, least significant first. For constraints whose
values exceed two words. -/
namespace Hence.Core.Math.Limbs
open EVM

def value : List Nat → Nat
  | [] => 0
  | a :: as => a + modulus * value as

/-- Product with a word, plus a carry. -/
def scale (w : Nat) : Nat → List Nat → List Nat
  | c, [] => [c]
  | c, a :: as => (a*w+c)%modulus :: scale w ((a*w+c)/modulus) as

theorem value_scale (w c : Nat) (as : List Nat) : value (scale w c as) = value as * w + c := by
  induction as generalizing c with
  | nil => simp [scale,value]
  | cons a as ih =>
    have e := Nat.mod_add_div (a*w+c) modulus
    simp only [scale,value,ih]
    generalize (a*w+c)%modulus = r at *
    generalize (a*w+c)/modulus = q at *
    generalize modulus = m at *
    grind

/-- The carry in machine operations. It is a word again. -/
theorem carry {a w c : Nat} (ha : a < modulus) (hw : w < modulus) (hc : c < modulus) :
    (a*w+c)%modulus = (a*w%modulus+c)%modulus ∧
    (EVM.Wide.high a w + flag ((a*w%modulus+c)%modulus < c))%modulus = (a*w+c)/modulus ∧
    (a*w+c)/modulus < modulus := by
  have p := EVM.Wide.product ha hw
  have b : a*w ≤ (modulus-1)*(modulus-1) := Nat.mul_le_mul (by omega) (by omega)
  have l := Nat.mod_lt (a*w) (show 0 < modulus by decide)
  unfold flag
  generalize EVM.Wide.high a w = h at *
  generalize a*w%modulus = l at *
  generalize a*w = n at *
  simp only [modulus,Nat.reducePow,Nat.reduceSub,Nat.reduceMul] at *
  split <;> omega

/-- Comparison starts at the most significant word. -/
def le : List Nat → List Nat → Bool
  | a :: as, b :: bs => if as = bs then a ≤ b else le as bs
  | _, _ => true

theorem value_lt_iff {a b x y : Nat} (ha : a < modulus) (hb : b < modulus) (ne : x ≠ y) :
    a + modulus*x ≤ b + modulus*y ↔ x ≤ y := by
  simp only [modulus,Nat.reducePow] at *; omega

theorem value_inj : ∀ {as bs : List Nat}, as.length = bs.length → (∀ a ∈ as, a < modulus) →
    (∀ b ∈ bs, b < modulus) → value as = value bs → as = bs
  | [],[],_,_,_,_ => rfl
  | a::as,b::bs,len,ha,hb,h => by
    have h0 := ha a (by simp)
    have h1 := hb b (by simp)
    simp only [value] at h
    have : a = b ∧ value as = value bs := by
      simp only [modulus,Nat.reducePow] at *; omega
    rw [this.1,value_inj (by simpa using len) (fun x m => ha x (by simp [m]))
      (fun x m => hb x (by simp [m])) this.2]

theorem le_iff : ∀ {as bs : List Nat}, as.length = bs.length → (∀ a ∈ as, a < modulus) →
    (∀ b ∈ bs, b < modulus) → (le as bs = true ↔ value as ≤ value bs)
  | [],[],_,_,_ => by simp [le]
  | a::as,b::bs,len,ha,hb => by
    have len : as.length = bs.length := by simpa using len
    have wa : ∀ x ∈ as, x < modulus := fun x m => ha x (by simp [m])
    have wb : ∀ x ∈ bs, x < modulus := fun x m => hb x (by simp [m])
    simp only [le,value]
    split
    · next eq => subst eq; simp
    · next ne =>
      rw [le_iff len wa wb,value_lt_iff (ha a (by simp)) (hb b (by simp))
        (fun e => ne (value_inj len wa wb e))]

end Hence.Core.Math.Limbs
