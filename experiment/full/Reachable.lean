import full.Search
namespace Proof.Search
open Proof.Curve
open Guard (cap amp)
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000

def invariantD (a x y z : Nat) :=
  lower (fun d => decide (d^4 ≤ product a x y z d)) 108 0 cap

def answer (a x y z w : Nat) : Guard.Input :=
  let d := invariantD a x y z
  ⟨a,d,virtual a w y z d,w,z,y,x⟩

-- The witness b is only used in the proof. It need not be computed on chain.
structure Domain (a x y z w : Nat) : Prop where
  ann : 0 < a
  small : a < amp
  input : x ≤ w
  size : w < cap
  out : 0 < y
  left : 3*x < cap
  right : 3*y < cap
  third : 3*z < cap
  anchor : ∃ b, 0 < b ∧ 4*y ≤ radius y*(b+1) ∧ b^4 ≤ product a x y z b

-- An explicit lower bound for D. No search is needed to check this premise.
theorem reserveProduct {a x y z w : Nat} (ha : 0 < a) (small : a < amp) (input : x ≤ w)
    (size : w < cap) (left : 3*x < cap) (right : 3*y < cap) (third : 3*z < cap)
    (out : 0 < y) (room : (min y (4*2^60))^2 ≤ 27*(x*z)) : Domain a x y z w := by
  let b : Nat := min y (4*2^60)
  have by' : b ≤ y := min_le_left _ _
  refine ⟨ha,small,input,size,out,left,right,third,b,by unfold b; omega,?_,?_⟩
  · unfold radius b
    rcases le_total y (4*2^60) with h|h
    · rw [min_eq_left h]
      exact (Nat.mul_le_mul_left 4 (Nat.le_succ y)).trans (Nat.mul_le_mul_right _ (by omega))
    · rw [min_eq_right h]
      omega
  have lin : b ≤ linear a x y z b := by
    have h := Nat.mul_le_mul_left a (show b ≤ x+y+z by omega)
    apply Nat.le_sub_of_add_le
    exact (Nat.add_comm b (a*b)).le.trans (Nat.add_le_add_right h b)
  calc
    b^4 = b^2*(b*b) := by ring
    _ ≤ 27*(x*z)*(y*linear a x y z b) := Nat.mul_le_mul room (Nat.mul_le_mul by' lin)
    _ = product a x y z b := by unfold product; ring

-- One whole token on the input and third axes suffices for every positive y.
theorem oneToken {a x y z w : Nat} (ha : 0 < a) (small : a < amp) (input : x ≤ w)
    (size : w < cap) (left : 3*x < cap) (right : 3*y < cap) (third : 3*z < cap)
    (fx : 10^18 ≤ x) (out : 0 < y) (fz : 10^18 ≤ z) : Domain a x y z w := by
  apply reserveProduct ha small input size left right third out
  calc
    _ ≤ (4*2^60)^2 := Nat.pow_le_pow_left (min_le_right _ _) _
    _ ≤ 27*(10^18*10^18) := by decide
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul fx fz)

theorem upper {a x y z w : Nat} (u : Domain a x y z w) :
    product a x y z cap < cap^4 := by
  have sum : x+y+z ≤ cap := by have := u.left; have := u.right; have := u.third; omega
  have lin : linear a x y z cap ≤ cap := by
    have h := Nat.mul_le_mul_left a sum
    unfold linear
    omega
  calc
    _ = (3*x)*(3*y)*(3*z)*linear a x y z cap := by unfold product; ring
    _ ≤ (3*x)*(3*y)*(3*z)*cap := Nat.mul_le_mul_left _ lin
    _ < cap*cap*cap*cap := by
      have pos : 0 < cap := by decide
      apply Nat.mul_lt_mul_of_pos_right _ pos
      exact Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt u.left u.right) u.third
    _ = _ := by ring

theorem decreases {a x y z d b : Nat} (ha : 0 < a) (lt : d ≤ b) :
    product a x y z b ≤ product a x y z d := by
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  have h := Nat.mul_le_mul_right (b-d) ha
  rw [Nat.one_mul,Nat.mul_sub] at h
  have le := Nat.mul_le_mul_left a lt
  unfold linear
  omega

theorem bracketD {a x y z w : Nat} (u : Domain a x y z w) :
    let d := invariantD a x y z
    0 < d ∧ d < cap ∧ 4*y ≤ radius y*(d+1) ∧
      d^4 ≤ product a x y z d ∧ product a x y z (d+1) < (d+1)^4 := by
  let d := invariantD a x y z
  let f := fun t => decide (t^4 ≤ product a x y z t)
  have h := bracket f 108 0 cap (by decide) (by decide)
    (by simp [f]) (by simpa [f] using upper u)
  simp only [f,decide_eq_true_eq,decide_eq_false_iff_not,not_le] at h
  change 0 ≤ d ∧ d < cap ∧ d^4 ≤ product a x y z d ∧ product a x y z (d+1) < (d+1)^4 at h
  obtain ⟨b,hb,room,low⟩ := u.anchor
  have db : b ≤ d := by
    by_contra! lt
    exact (Nat.pow_le_pow_left lt 4).not_gt
      ((low.trans (decreases u.ann lt)).trans_lt h.2.2.2)
  exact ⟨hb.trans_le db,h.2.1,room.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ db)),h.2.2⟩

theorem complete {a x y z w : Nat} (u : Domain a x y z w) :
    Guard.valid (answer a x y z w) ∧ (answer a x y z w).v+1 ≤ y := by
  obtain ⟨hd,small,room,lo,hi⟩ := bracketD u
  have before := pre u.out room lo hi.le
  have sy : y < cap := by have := u.right; omega
  have after := post hd u.out sy (lo.trans (monotone u.input le_rfl))
  have range : Guard.bounded (answer a x y z w) := by
    exact decide_eq_true ⟨u.small,small,lt_trans after.1 sy,u.size,by
      change z < cap; have := u.third; omega,sy,u.input.trans_lt u.size,hd⟩
  exact ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨range,before⟩,after.2⟩,after.1⟩
end Proof.Search
