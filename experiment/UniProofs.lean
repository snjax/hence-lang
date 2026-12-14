import Quotations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem floor_correct (n d : Nat) (hd : 0 < d) : floorOf (n/d) n d := by
  exact ⟨hd, Nat.div_mul_le_self .., (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)⟩

theorem above_correct (n d : Nat) (hd : 0 < d) : above (n/d+1) n d := by
  obtain ⟨_, h, g⟩ := floor_correct n d hd
  exact ⟨hd, g, by rw [Nat.add_mul, Nat.one_mul]; omega⟩

namespace Uni

theorem in_correct (x y a s : Nat) (hx : 0 < x) :
    swapIn x y a (exactIn a x y) s s := by
  refine ⟨rfl, ?_⟩
  change floorOf (a * net * y / (x * base + a * net)) _ _
  rw [Nat.mul_comm a net, Nat.mul_comm x base]
  exact floor_correct _ _ (by unfold base; omega)

theorem out_correct (x y b s : Nat) (h : b < y) :
    swapOut x y (exactOut b x y) b s s := by
  refine ⟨rfl, h, ?_⟩
  change above (x * b * base / ((y - b) * net) + 1) _ _
  rw [Nat.mul_comm (x*b) base, ← Nat.mul_assoc, Nat.mul_comm (y-b) net]
  exact above_correct _ _ (by unfold net; omega)

theorem in_product {x y dx dy s t : Nat} (hx : 0 < x)
    (h : swapIn x y dx dy s t) : product x y dx dy := by
  have bound := h.2.2.1
  unfold net base at bound
  have le : dy ≤ y := by
    by_contra! bad
    have h1 := Nat.mul_lt_mul_of_pos_right bad (show 0 < 1000*x + 997*dx by omega)
    nlinarith [Nat.zero_le (x*y)]
  have rest : y - dy + dy = y := Nat.sub_add_cancel le
  refine ⟨le, ?_⟩
  nlinarith [congrArg (x * ·) rest, congrArg (dx * ·) rest, Nat.zero_le (x * dy)]

theorem out_product {x y dx dy s t : Nat} (h : swapOut x y dx dy s t) :
    product x y dx dy := by
  have bound := h.2.2.2.1
  unfold net base at bound
  have le := Nat.le_of_lt h.2.1
  have rest : y - dy + dy = y := Nat.sub_add_cancel le
  refine ⟨le, ?_⟩
  nlinarith [congrArg (x * ·) rest, Nat.zero_le (x*dy)]

theorem add_correct (x y s a : Nat) (hx : 0 < x) :
    addLiquidity x y s a (a*y/x + 1) (a*s/x) :=
  ⟨above_correct _ _ hx, floor_correct _ _ hx⟩

theorem burn_correct (x y s b : Nat) (hs : 0 < s) (hb : b ≤ s) :
    removeLiquidity x y s b (b*x/s) (b*y/s) :=
  ⟨hb, floor_correct _ _ hs, floor_correct _ _ hs⟩

-- The lower endpoints are integer floors. Initial liquidity follows a different rule.
theorem burn_bounds {x y s b a z : Nat} (h : removeLiquidity x y s b a z) :
    a ≤ x ∧ z ≤ y := by
  obtain ⟨le, ⟨hs, p, _⟩, ⟨_, q, _⟩⟩ := h
  constructor
  · exact Nat.le_of_mul_le_mul_right (by nlinarith : a*s ≤ x*s) hs
  · exact Nat.le_of_mul_le_mul_right (by nlinarith : z*s ≤ y*s) hs

#print axioms in_correct
#print axioms out_correct
#print axioms in_product
#print axioms out_product
#print axioms add_correct
#print axioms burn_correct
#print axioms burn_bounds
end Uni
