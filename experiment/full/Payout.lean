import full.CurveProtocol
namespace Proof.Curve
open Curve3Pool
set_option maxHeartbeats 3000000

noncomputable def net (f : Nat) : ℝ := 1 - (f:ℝ)/10^10

theorem roundFee (g f u : Nat) (hf : f ≤ Curve.feeBase) (hu : 0 < u) :
    |(Curve.paid g f u:ℝ)*u - net f*g| ≤ (u:ℝ) := by
  let charge := f*g/Curve.feeBase
  let pay := Curve.paid g f u
  have cut := Curve.fee_le g f hf
  have f1 : floorOf charge (f*g) Curve.feeBase := floor_correct _ _ (by decide)
  have f2 : floorOf pay (g-charge) u := floor_correct _ _ hu
  obtain ⟨_,l1,h1⟩ := f1
  obtain ⟨_,l2,h2⟩ := f2
  change charge ≤ g at cut
  have lo : pay*u+charge ≤ g := by omega
  have hi : g < (pay+1)*u+charge := by omega
  have a : (pay:ℝ)*u+charge ≤ g := by exact_mod_cast lo
  have b : (g:ℝ) < ((pay:ℝ)+1)*u+charge := by exact_mod_cast hi
  have c : (charge:ℝ)*10^10 ≤ (f:ℝ)*g := by exact_mod_cast l1
  have d : (f:ℝ)*g < ((charge:ℝ)+1)*10^10 := by exact_mod_cast h1
  have e : (1:ℝ) ≤ u := by exact_mod_cast hu
  change |(pay:ℝ)*u - net f*g| ≤ (u:ℝ)
  rw [net,abs_le]
  constructor <;> linarith only [a,b,c,d,e]

theorem payout (o : Order) (f a : Nat) (ok : admit o f a) :
    let u := unit o.j
    ∃ r : ℝ, 0 ≤ r ∧ Curve.residual o.ann o.x o.z o.d r = 0 ∧
      |(Curve.paid o.gross f u:ℝ)*u - net f*(o.initial - r)| ≤ (u:ℝ) + 5 + |r| / 10^18 := by
  obtain ⟨priced,_,tr,_,feesOk,_⟩ := settledTrade o f a ok
  obtain ⟨r,hr,eq,err⟩ := grossError priced tr.2.2
  have hf : f ≤ Curve.feeBase := feesOk.1
  have h : (f:ℝ) ≤ 10^10 := by exact_mod_cast hf
  have zero := Nat.cast_nonneg (α := ℝ) f
  have low : 0 ≤ net f := by unfold net; linarith
  have high : net f ≤ 1 := by unfold net; linarith
  have err' := mul_le_mul_of_nonneg_left err low
  have upper := mul_le_of_le_one_left (by positivity : (0:ℝ) ≤ 5 + |r| / 10^18) high
  have scaled := err'.trans upper
  rw [← abs_of_nonneg low,← abs_mul, mul_sub] at scaled
  have paid := roundFee o.gross f (unit o.j) hf (by unfold unit; split <;> decide)
  refine ⟨r,hr,eq,?_⟩
  rw [abs_le] at paid scaled ⊢
  constructor <;> linarith only [paid,scaled]
-- Reduce both sides to the ideal points at the same D.
theorem twoRoots (o : Order) (f a : Nat) (ok : admit o f a) :
    let u := unit o.j
    ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧
      Curve.residual o.ann (normalized o.pool o.first) (normalized o.pool o.last) o.d r = 0 ∧
      Curve.residual o.ann o.x o.z o.d s = 0 ∧
      |(Curve.paid o.gross f u:ℝ)*u - net f*(r-s)| ≤ (u:ℝ) + 9 + (r+s)/10^18 := by
  obtain ⟨⟨⟨r,hr,eq,err⟩,_⟩,_,_,_,feesOk,_⟩ := settledTrade o f a ok
  obtain ⟨s,hs,eqs,paid⟩ := payout o f a ok
  have hf : f ≤ Curve.feeBase := feesOk.1
  have h : (f:ℝ) ≤ 10^10 := by exact_mod_cast hf
  have zero := Nat.cast_nonneg (α := ℝ) f
  have low : 0 ≤ net f := by unfold net; linarith
  have high : net f ≤ 1 := by unfold net; linarith
  rw [accurate,abs_of_nonneg hr] at err
  have scaled := (mul_le_mul_of_nonneg_left err low).trans
    (mul_le_of_le_one_left (by positivity) high)
  rw [← abs_of_nonneg low,← abs_mul,abs_le] at scaled
  rw [abs_of_nonneg hs,abs_le] at paid
  refine ⟨r,s,hr,hs,eq,eqs,?_⟩
  rw [abs_le]
  constructor <;> linarith only [paid,scaled]
end Proof.Curve
