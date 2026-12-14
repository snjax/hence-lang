import ir.Skew
import full.Spec

namespace Proof.Curve
open Curve3Pool
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000


def radius (y : Nat) := 4 + y / 2^60
def linear (a x y z d : Nat) := a*(x+y+z)+d - a*d
def product (a x y z d : Nat) := x*z * (27*y*linear a x y z d)
def check (a x y z d : Nat) :=
  decide (product a x (y-radius y) z d ≤ d^4 ∧ d^4 ≤ product a x (y+radius y) z d)

theorem relative (y : Nat) : (radius y - 4)*10^18 ≤ y-radius y := by
  unfold radius
  omega

theorem tight {y : Nat} {r : ℝ}
    (lo : ((y-radius y : Nat) : ℝ) ≤ r) (hi : r ≤ ((y+radius y : Nat) : ℝ)) :
    accurate y r := by
  have hr := (Nat.cast_nonneg (α := ℝ) _).trans lo
  have budget : (radius y : ℝ)*10^18 ≤ 4*10^18 + ((y-radius y : Nat) : ℝ) := by
    have t : radius y * 10^18 ≤ 4*10^18 + (y-radius y) := by
      have h := relative y
      rw [Nat.sub_mul] at h
      exact (Nat.sub_le_iff_le_add.mp h).trans (Nat.add_comm _ _).le
    exact_mod_cast t
  have le : (y:ℝ) ≤ ((y-radius y : Nat) : ℝ) + radius y := by
    exact_mod_cast (show y ≤ y-radius y+radius y by omega)
  rw [Nat.cast_add] at hi
  unfold accurate
  rw [abs_of_nonneg hr,abs_le]
  constructor <;> linarith

theorem signTest (a x y z d : Nat) (hd : 0 < d) :
    (product a x y z d ≤ d^4 ↔ left a x z d y ≤ right a x z d y) ∧
    (d^4 ≤ product a x y z d ↔ right a x z d y ≤ left a x z d y) := by
  have t : product a x y z d = left a x z d y - a*d*(27*x*y*z) := by
    unfold product linear left
    rw [Nat.mul_sub, Nat.mul_sub]
    congr 1 <;> ring
  have pos : 0 < d^4 := by positivity
  rw [t]
  unfold right
  omega

theorem certified {a x y z d : Nat} (hd : 0 < d) (h : check a x y z d) :
    point a x y z d := by
  obtain ⟨l,u⟩ := of_decide_eq_true h
  have ll := (signTest a x _ z d hd).1.mp l
  have uu := (signTest a x _ z d hd).2.mp u
  unfold left right at ll uu
  have lo : Curve.residual a x z d (↑(y-radius y : Nat)) ≤ 0 := by
    unfold Curve.residual
    apply sub_nonpos.mpr
    exact_mod_cast ll
  have hi : 0 ≤ Curve.residual a x z d (↑(y+radius y : Nat)) := by
    unfold Curve.residual
    apply sub_nonneg.mpr
    exact_mod_cast uu
  have le : ((y-radius y : Nat) : ℝ) ≤ ((y+radius y : Nat) : ℝ) := by
    exact_mod_cast (show y-radius y ≤ y+radius y by omega)
  obtain ⟨r,h1,h2,eq⟩ := Curve.witness _ _ _ _ _ _ le lo hi
  exact ⟨r,(Nat.cast_nonneg _).trans h1,eq,tight h1 h2⟩

-- Existing DSL Tolerance has integral ppm. Retain the stronger real bound
-- in addition to the implication into this older interface.
theorem dsl {a x y z d : Nat} (h : point a x y z d) :
    surface a x y z d ⟨4,1⟩ := by
  obtain ⟨r,hr,eq,ok⟩ := h
  refine ⟨r,hr,eq,?_⟩
  unfold accurate at ok
  norm_num [Tolerance.accepts, abs_of_nonneg hr] at ok ⊢
  linarith

def conforms (o : Order) :=
  point o.ann (normalized o.pool o.first) o.initial (normalized o.pool o.last) o.d ∧
  point o.ann o.x o.y o.z o.d

def passes (o : Order) :=
  decide (o.d > 0 ∧ o.i ≠ o.j ∧ o.y+1 ≤ o.initial) &&
  check o.ann (normalized o.pool o.first) o.initial (normalized o.pool o.last) o.d &&
  check o.ann o.x o.y o.z o.d

theorem settlement (o : Order) (ok : passes o) (f a : Nat)
    (hf : f ≤ Curve.feeBase) (ha : a ≤ Curve.feeBase) :
    conforms o ∧ o.correct ⟨4,1⟩ f a := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hd,ne,le⟩,p⟩,q⟩ := ok
  have before := certified hd p
  have after := certified hd q
  exact ⟨⟨before,after⟩,o.ofTrade ne ⟨dsl before,dsl after,le⟩ hf ha⟩

-- Compare gross amount with the ideal point of the same D, before fees.
theorem grossError {o : Order} (ok : conforms o) (le : o.y+1 ≤ o.initial) :
    ∃ r : ℝ, 0 ≤ r ∧ Curve.residual o.ann o.x o.z o.d r = 0 ∧
      |(o.gross:ℝ) - (o.initial - r)| ≤ 5 + |r| / 10^18 := by
  obtain ⟨r,hr,eq,err⟩ := ok.2
  have sum : (o.gross:ℝ) + o.y + 1 = o.initial := by
    exact_mod_cast (show o.gross + o.y + 1 = o.initial by unfold Order.gross; omega)
  refine ⟨r,hr,eq,?_⟩
  rw [accurate,abs_le] at err
  rw [abs_le]
  constructor <;> linarith

theorem grid : Grid.orders.all passes = true := by decide +kernel

theorem examples :
    passes Curve3Pool.Precision.exampleOrder ∧
    check 6000 IR.Pool.Skew.x IR.Pool.Skew.y IR.Pool.Skew.x IR.Pool.Skew.d0 ∧
    check 6000 (IR.Pool.Skew.x + IR.Pool.Skew.dx) IR.Pool.Skew.v0 IR.Pool.Skew.x IR.Pool.Skew.d0 := by
  decide +kernel
end Proof.Curve
