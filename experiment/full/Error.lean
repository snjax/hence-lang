import full.Path

namespace Proof.Curve
open Curve3Pool
set_option maxHeartbeats 4000000

-- A consequence of the DSL alone. The ideal swap compares two real roots at
-- the same D. This statement is independent of Newton and the guard.
def estimate (p : Pool) (q : Request) (n : Nat) : Prop :=
  let x := normalized p q.i
  let z := normalized p ⟨(3-q.i.val-q.j.val)%3, Nat.mod_lt _ (by decide)⟩
  let u := unit q.j
  ∃ (d : Nat) (r s : ℝ), 0 < d ∧ 0 ≤ r ∧ 0 ≤ s ∧
    Curve.residual q.ann x z d r = 0 ∧
    Curve.residual q.ann (x + q.received * unit q.i : Nat) z d s = 0 ∧
    |(n:ℝ)*u - net q.fee*(r-s)| ≤ (u:ℝ) + 9 + (r+s)/10^18

private theorem factor {f : Nat} (hf : f ≤ Curve.feeBase) : 0 ≤ net f ∧ net f ≤ 1 := by
  have h : (f:ℝ) ≤ 10^10 := by exact_mod_cast hf
  have z := Nat.cast_nonneg (α := ℝ) f
  unfold net
  constructor <;> linarith

theorem forRoots {y u f n g v : Nat} {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (br : accurate y r) (bs : accurate v s)
    (sum : g + v + 1 = y) (hf : f ≤ Curve.feeBase)
    (rounding : |(n:ℝ)*u - net f*g| ≤ (u:ℝ)) :
    |(n:ℝ)*u - net f*(r-s)| ≤ (u:ℝ)+9+(r+s)/10^18 := by
  rw [accurate,abs_of_nonneg hr,abs_le] at br
  rw [accurate,abs_of_nonneg hs,abs_le] at bs
  have gsum : (g:ℝ) + v + 1 = y := by exact_mod_cast sum
  have diff : |(g:ℝ) - (r-s)| ≤ 9 + (r+s)/10^18 := by
    rw [abs_le]
    constructor <;> linarith only [br,bs,gsum]
  obtain ⟨lo,hi⟩ := factor hf
  have h := (mul_le_mul_of_nonneg_left diff lo).trans
    (mul_le_of_le_one_left (by positivity) hi)
  rw [← abs_of_nonneg lo,← abs_mul,mul_sub,abs_le] at h
  rw [abs_le] at rounding ⊢
  constructor <;> linarith only [rounding,h]

theorem fromPrice {p : Pool} {q : Request} {d v g n : Nat}
    (priceOk : price p q d v g) (hf : q.fee ≤ Curve.feeBase)
    (rounding : |(n:ℝ)*unit q.j - net q.fee*g| ≤ (unit q.j:ℝ)) : estimate p q n := by
  obtain ⟨_,hd,⟨r,hr,pr,br⟩,⟨s,hs,ps,bs⟩,sum⟩ := priceOk
  refine ⟨d,r,s,hd,hr,hs,pr,ps,?_⟩
  exact forRoots hr hs br bs sum hf rounding

theorem fillEstimate {p t : Pool} {q : Request} {n : Nat} (ok : fill p q n t) : estimate p q n := by
  obtain ⟨_,d,v,g,_,h,⟨hf,_,⟨hu,lo,hi⟩,_⟩,_⟩ := ok
  apply fromPrice h hf
  have pay : Curve.paid g q.fee (unit q.j) = n := Nat.div_eq_of_lt_le lo hi
  rw [← pay]
  exact roundFee _ _ _ hf hu

-- The historical view rounds the gross before charging the fee.
theorem roundView {g f u n : Nat} (hf : f ≤ Curve.feeBase) (hu : 0 < u)
    (ok : get_dy g f u n) : |(n:ℝ)*u - net f*g| ≤ (u:ℝ) := by
  let a := g/u
  let c := f*a/Curve.feeBase
  have sum : (n:ℝ) + c = a := by
    change n + c = a at ok
    exact_mod_cast ok
  have al : (a:ℝ)*u ≤ g := by exact_mod_cast (floor_correct g u hu).2.1
  have ah : (g:ℝ) < ((a:ℝ)+1)*u := by exact_mod_cast (floor_correct g u hu).2.2
  have cl : (c:ℝ)*10^10 ≤ (f:ℝ)*a := by
    exact_mod_cast (floor_correct (f*a) Curve.feeBase (by decide)).2.1
  have ch : (f:ℝ)*a < ((c:ℝ)+1)*10^10 := by
    exact_mod_cast (floor_correct (f*a) Curve.feeBase (by decide)).2.2
  have lower : net f*a ≤ n := by unfold net; linarith only [cl,sum]
  have upper : (n:ℝ) ≤ net f*a + 1 := by unfold net; linarith only [ch,sum]
  obtain ⟨lo,hi⟩ := factor hf
  have up := Nat.cast_nonneg (α := ℝ) u
  rw [abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right lower up,
      mul_le_mul_of_nonneg_left ah.le lo,mul_le_of_le_one_left up hi]
  · linarith only [mul_le_mul_of_nonneg_right upper up,mul_le_mul_of_nonneg_left al lo]

theorem quoteEstimate {p : Pool} {q : Request} {n : Nat}
    (hf : q.fee ≤ Curve.feeBase) (ok : quote p q n) : estimate p q n := by
  obtain ⟨d,v,g,h,fee⟩ := ok
  exact fromPrice h hf (roundView hf (by unfold unit; split <;> decide) fee)

theorem returnedEstimate (p : Pool) (q : Request) (d v : Nat)
    (e : AMM.Frame) (m b s : AMM.Store) (x y : Nat) (tail : List Nat)
    (state : QuoteFrame p q d v e m b s) (ne : q.i ≠ q.j)
    (fee : q.fee ≤ Curve.feeBase) (n : Nat)
    (returned : Return.fromLoop e m s (x::y::Return.saved b tail) = .ok s [n] []) :
    estimate p q n := by
  have result := totalQuote p q d v e m b s x y tail state ne fee
  rw [returned] at result
  dsimp only at result
  split at result
  · obtain ⟨k,eq,h⟩ := result
    cases eq
    exact quoteEstimate fee h
  · contradiction
end Proof.Curve
