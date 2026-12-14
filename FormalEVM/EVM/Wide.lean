import FormalEVM.EVM.Machine

namespace FormalEVM.EVM.Wide

/-- High limb, using the Cancun MULMOD, MUL, LT and two SUB operations. -/
def high (x y : Nat) :=
  let mm := x*y % (modulus-1)
  let lo := x*y % modulus
  ((mm + modulus - lo) % modulus + modulus - flag (mm < lo)) % modulus

theorem high_eq {x y : Nat} (hx : x < modulus) (hy : y < modulus) :
    high x y = x*y / modulus := by
  let n := x*y
  let h := n / modulus
  let l := n % modulus
  have bound : n ≤ (modulus-1)*(modulus-1) := Nat.mul_le_mul (by omega) (by omega)
  have split : n = l + h + (modulus-1)*h := by
    have parts := Nat.mod_add_div n modulus
    change l + modulus * h = n at parts
    simp only [modulus,Nat.reducePow,Nat.reduceSub,Nat.reduceMul] at *
    omega
  have eq : n % (modulus-1) = (l+h) % (modulus-1) := by
    conv => lhs; congr; rw [split]
    exact Nat.add_mul_mod_self_left (l+h) (modulus-1) h
  change ((n % (modulus-1) + modulus - l) % modulus + modulus -
    flag (n % (modulus-1) < l)) % modulus = h
  rw [eq,flag]
  dsimp only [l,h] at *
  simp only [modulus,Nat.reducePow,Nat.reduceSub,Nat.reduceMul] at *
  split <;> omega

theorem product {x y : Nat} (hx : x < modulus) (hy : y < modulus) :
    x*y % modulus + modulus * high x y = x*y := by
  rw [high_eq hx hy,Nat.mod_add_div]

theorem ge {h l h' l' : Nat} (lo : l < modulus) (lo' : l' < modulus) :
    (h > h' ∨ h = h' ∧ l ≥ l') ↔ l' + modulus*h' ≤ l + modulus*h := by
  simp only [modulus,Nat.reducePow] at *
  omega

end FormalEVM.EVM.Wide
