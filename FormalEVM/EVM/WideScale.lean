import FormalEVM.EVM.Wide

namespace FormalEVM.EVM.Wide

variable {u h l : Nat}

theorem high_lt (a : u < modulus) (b : l < modulus) : high u l < modulus := by
  rw [high_eq a b,Nat.div_lt_iff_lt_mul (by decide)]
  exact Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt a) b (by decide)

theorem low_lt (x : Nat) : x % modulus < modulus := Nat.mod_lt _ (by decide)

/-- Scale two limbs by one word. Either the two low limbs are exact, or the
    third limb is nonzero and the product exceeds all two-word quantities. -/
def mid (u h l : Nat) := (high u l + u*h%modulus)%modulus

theorem scale (hu : u < modulus) (hh : h < modulus) (hl : l < modulus) :
    (high u h = 0 ∧ high u l ≤ mid u h l ∧
      u*l%modulus + modulus * mid u h l = u*(l+modulus*h)) ∨
    ((high u h ≠ 0 ∨ mid u h l < high u l) ∧ modulus*modulus ≤ u*(l+modulus*h)) := by
  have part : u*(l+modulus*h) =
      u*l%modulus + modulus*(high u l + u*h%modulus) +
      modulus*modulus*high u h := by
    rw [Nat.mul_add modulus,←Nat.add_assoc,product hu hl,
      Nat.add_assoc, Nat.mul_assoc modulus modulus,←Nat.mul_add,product hu hh,
      Nat.mul_add u, Nat.mul_left_comm u modulus]
  have carry := high_lt hu hl
  have low := low_lt (u*h)
  unfold mid
  rw [part]
  simp only [modulus,Nat.reducePow,Nat.reduceMul] at *
  omega

theorem scale_small (hu : u < modulus) (hh : h < modulus) (hl : l < modulus)
    (fits : u*(l+modulus*h) < modulus*modulus) :
    u*l%modulus + modulus * mid u h l = u*(l+modulus*h) := by
  rcases scale hu hh hl with ⟨_,_,p⟩|⟨_,p⟩
  · exact p
  · exact False.elim (Nat.not_le_of_lt fits p)

end FormalEVM.EVM.Wide
