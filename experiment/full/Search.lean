import full.Error

namespace Proof.Search
open Proof.Curve
open Guard (cap amp)
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

-- No monotonicity premise. Keep a bracket, halve it once per bit.
def lower (ok : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0,l,_ => l
  | n+1,l,h =>
    let m := (l+h)/2
    if ok m then lower ok n m h else lower ok n l m

theorem bracket (ok : Nat → Bool) (n l h : Nat) (lt : l < h) (size : h ≤ l+2^n)
    (first : ok l) (last : ok h = false) :
    let r := lower ok n l h
    l ≤ r ∧ r < h ∧ ok r ∧ ok (r+1) = false := by
  induction n generalizing l h with
  | zero =>
    rw [pow_zero] at size
    have e : l+1 = h := by omega
    exact ⟨le_rfl,lt,first,e.symm ▸ last⟩
  | succ n ih =>
    rw [pow_succ] at size
    rw [lower]
    dsimp only
    split
    next yes =>
      obtain ⟨lo,hi,t,f⟩ := ih ((l+h)/2) h (by omega) (by omega) yes last
      exact ⟨le_trans (by omega) lo,hi,t,f⟩
    next no =>
      have ne : l ≠ (l+h)/2 := by intro eq; exact no (eq ▸ first)
      obtain ⟨lo,hi,t,f⟩ := ih l ((l+h)/2) (by omega) (by omega) first (by simpa using no)
      exact ⟨lo,lt_trans hi (by omega),t,f⟩

theorem monotone {a x w y v z d : Nat} (hx : x ≤ w) (hy : y ≤ v) :
    product a x y z d ≤ product a w v z d := by
  apply Nat.mul_le_mul (Nat.mul_le_mul_right z hx)
  apply Nat.mul_le_mul (Nat.mul_le_mul_left 27 hy)
  unfold linear
  exact Nat.sub_le_sub_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left a (Nat.add_le_add_right (Nat.add_le_add hx hy) z)) d) _

-- Bracket the real root for the virtual output with adjacent integer reserves.
def virtual (a w y z d : Nat) :=
  lower (fun t => decide (product a w t z d < d^4)) 108 0 y

theorem post {a w y z d : Nat} (hd : 0 < d) (hy : 0 < y) (size : y < cap)
    (high : d^4 ≤ product a w y z d) :
    let v := virtual a w y z d
    v+1 ≤ y ∧ check a w v z d := by
  let f := fun t => decide (product a w t z d < d^4)
  have b := bracket f 108 0 y hy (by unfold cap at size; omega)
    (by simp [f,product,hd]) (by simp [f,high])
  simp only [f,decide_eq_true_eq,decide_eq_false_iff_not,not_lt] at b
  obtain ⟨_,lt,lo,hi⟩ := b
  refine ⟨lt,decide_eq_true ⟨le_trans (monotone le_rfl (Nat.sub_le _ _)) lo.le,
    le_trans hi (monotone le_rfl ?_)⟩⟩
  exact Nat.add_le_add_left (by unfold radius; omega) _

-- If y - e times (d+1)^4 is below y times d^4, rounding d down can
-- be compensated for on the output axis.
theorem fourth {d y e : Nat} (h : 4*y ≤ e*(d+1)) :
    (y-e)*(d+1)^4 ≤ y*d^4 := by
  have diff : (d+1)^4 ≤ d^4+4*(d+1)^3 := by
    nlinarith [Nat.zero_le (d^2)]
  have hh := Nat.mul_le_mul_right ((d+1)^3) h
  rw [Nat.sub_mul]
  apply Nat.sub_le_iff_le_add.mpr
  calc
    _ ≤ y*(d^4+4*(d+1)^3) := Nat.mul_le_mul_left y diff
    _ = y*d^4+4*y*(d+1)^3 := by ring
    _ ≤ y*d^4+e*(d+1)*(d+1)^3 := Nat.add_le_add_left hh _
    _ = _ := by ring

theorem pre {a x y z d : Nat} (hy : 0 < y)
    (room : 4*y ≤ radius y * (d+1))
    (below : d^4 ≤ product a x y z d)
    (above : product a x y z (d+1) ≤ (d+1)^4) : check a x y z d := by
  apply decide_eq_true
  refine ⟨?_,below.trans (monotone le_rfl (Nat.le_add_right _ _))⟩
  by_cases large : radius y ≤ y
  · have gap : y-radius y+1 ≤ y := by unfold radius at *; omega
    have le : linear a x (y-radius y) z d ≤ linear a x y z (d+1) := by
      have t := Nat.mul_le_mul_left a (show x+(y-radius y)+z+1 ≤ x+y+z by omega)
      unfold linear
      rw [Nat.mul_add, Nat.mul_one] at t
      rw [Nat.mul_add a d, Nat.mul_one]
      omega
    apply Nat.le_of_mul_le_mul_left _ hy
    calc
      _ = (y-radius y) * (x*z*(27*y*linear a x (y-radius y) z d)) := by unfold product; ring
      _ ≤ (y-radius y) * product a x y z (d+1) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le))
      _ ≤ (y-radius y)*(d+1)^4 := Nat.mul_le_mul_left _ above
      _ ≤ y*d^4 := fourth room
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge large),product]
end Proof.Search
