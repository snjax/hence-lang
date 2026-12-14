import full.Error

namespace Proof.Curve
open Curve3Pool
set_option maxHeartbeats 5000000

-- Computable before the swap. Only the current output reserve and its unit
-- matter for the error bound, even when a different admissible D is used.
noncomputable def budget (y u : Nat) : ℝ :=
  (u:ℝ) + 9 + (2*(y:ℝ)+7)/(10^18-1)

theorem reserveBound {r s : ℝ} {y v u : Nat}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (a : accurate y r) (b : accurate v s) (le : v+1 ≤ y) :
    (u:ℝ) + 9 + (r+s)/10^18 ≤ budget y u := by
  rw [accurate,abs_of_nonneg hr,abs_le] at a
  rw [accurate,abs_of_nonneg hs,abs_le] at b
  have cap : (v:ℝ)+1 ≤ y := by exact_mod_cast le
  unfold budget
  linarith only [a,b,cap]

-- Retrieve the very witnesses used by the price relation, so the estimate
-- cannot rely on a better choice of the invariant after observing the payout.
def within (p : Pool) (q : Request) (n d v : Nat) : Prop :=
  let x := normalized p q.i
  let z := normalized p ⟨(3-q.i.val-q.j.val)%3, Nat.mod_lt _ (by decide)⟩
  let u := unit q.j
  ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ accurate (normalized p q.j) r ∧ accurate v s ∧
    Curve.residual q.ann x z d r = 0 ∧
    Curve.residual q.ann (x + q.received * unit q.i : Nat) z d s = 0 ∧
    |(n:ℝ)*u - net q.fee*(r-s)| ≤ budget (normalized p q.j) u

theorem costOfRounding {p : Pool} {q : Request} {d v g n : Nat}
    (priceOk : price p q d v g) (hf : q.fee ≤ Curve.feeBase)
    (rounding : |(n:ℝ)*unit q.j - net q.fee*g| ≤ (unit q.j:ℝ)) : within p q n d v := by
  obtain ⟨_,_,⟨r,hr,pr,br⟩,⟨s,hs,ps,bs⟩,sum⟩ := priceOk
  refine ⟨r,s,hr,hs,br,bs,pr,ps,?_⟩
  exact (forRoots hr hs br bs sum hf rounding).trans (reserveBound hr hs br bs (by omega))

theorem tradeBudget {p : Pool} {q : Request} {d v g n admin : Nat}
    (h : price p q d v g) (f : fees g q.fee q.adminFee (unit q.j) n admin) :
    within p q n d v := by
  obtain ⟨hf,_,⟨hu,lo,hi⟩,_⟩ := f
  apply costOfRounding h hf
  have pay : Curve.paid g q.fee (unit q.j) = n := Nat.div_eq_of_lt_le lo hi
  rw [← pay]
  exact roundFee _ _ _ hf hu

theorem viewBudget {p : Pool} {q : Request} {d v g n : Nat}
    (h : price p q d v g) (hf : q.fee ≤ Curve.feeBase)
    (f : get_dy g q.fee (unit q.j) n) : within p q n d v :=
  costOfRounding h hf (roundView hf (by unfold unit; split <;> decide) f)

theorem million {y u : Nat} (hy : y ≤ 10^24) :
    budget y u < (u:ℝ) + 2000010 := by
  have h : (y:ℝ) ≤ 10^24 := by exact_mod_cast hy
  unfold budget
  linarith
end Proof.Curve
