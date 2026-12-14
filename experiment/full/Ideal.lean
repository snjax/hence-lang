import full.SearchProof

namespace Proof.Search
open Proof.Curve Curve3Pool
set_option maxHeartbeats 5000000

-- For this algorithm we can compare against a real invariant through the
-- actual reserves. There is no tolerance on the initial point in this lemma.
theorem upperStep {a x t z d y : Nat} (base : d^4 ≤ product a x t z d)
    (room : 4*y ≤ radius y*(d+1)) (fits : t+radius y ≤ y) (pos : 0 < t) :
    (d+1)^4 ≤ product a x (t+radius y) z (d+1) := by
  have gap := fourth ((Nat.mul_le_mul_left 4 fits).trans room)
  rw [Nat.add_sub_cancel] at gap
  have lin : linear a x t z d ≤ linear a x (t+radius y) z (d+1) := by
    have le := Nat.mul_le_mul_left a (show x+t+z+1 ≤ x+(t+radius y)+z by unfold radius; omega)
    unfold linear
    rw [Nat.mul_add, Nat.mul_one] at le
    rw [Nat.mul_add a d, Nat.mul_one]
    omega
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ ≤ (t+radius y)*d^4 := gap
    _ ≤ (t+radius y)*product a x t z d := Nat.mul_le_mul_left _ base
    _ = t*(x*z*(27*(t+radius y)*linear a x t z d)) := by unfold product; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lin))

private theorem posSign {a x y z d : Nat} (hd : 0 < d) (h : d^4 ≤ product a x y z d) :
    0 ≤ Curve.residual a x z d y := by
  have le := (signTest _ _ _ _ _ hd).2.mp h
  unfold left right at le
  exact sub_nonneg.mpr (by exact_mod_cast le)

private theorem negSign {a x y z d : Nat} (hd : 0 < d) (h : product a x y z d ≤ d^4) :
    Curve.residual a x z d y ≤ 0 := by
  have le := (signTest _ _ _ _ _ hd).1.mp h
  unfold left right at le
  exact sub_nonpos.mpr (by exact_mod_cast le)

private theorem strictlyFalling {a : Nat} (ha : 0 < a) (x y z : Nat) {p q : ℝ}
    (hp : 0 ≤ p) (lt : p < q) : Curve.residual a x z q y < Curve.residual a x z p y := by
  have h : (1:ℝ) ≤ a := by exact_mod_cast ha
  have m := mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr lt.le))
    (by positivity : (0:ℝ) ≤ 27*x*y*z)
  unfold Curve.residual
  have power : p^4 < q^4 := pow_lt_pow_left₀ lt hp (by decide)
  linarith only [m,power]

theorem falling {a : Nat} (ha : 0 < a) (x y z : Nat) {p q : ℝ}
    (hp : 0 ≤ p) (le : p ≤ q) : Curve.residual a x z q y ≤ Curve.residual a x z p y := by
  rcases le.eq_or_lt with rfl|lt
  · exact le_rfl
  · exact (strictlyFalling ha x y z hp lt).le

-- Existence in idealFromBytes cannot be satisfied by picking a more
-- convenient reference surface or a different non-negative output root.
theorem uniqueIdeal {a x y z w : Nat} {D E s t : ℝ} (ha : 0 < a)
    (dp : 0 < D) (ep : 0 < E) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (p : Curve.residual a x z D y = 0) (q : Curve.residual a x z E y = 0)
    (r : Curve.residual a w z D s = 0) (u : Curve.residual a w z E t = 0) :
    D = E ∧ s = t := by
  have eq : D = E := by
    rcases lt_trichotomy D E with lt|eq|gt
    · exact False.elim ((strictlyFalling ha x y z dp.le lt).ne (q.trans p.symm))
    · exact eq
    · exact False.elim ((strictlyFalling ha x y z ep.le gt).ne (p.trans q.symm))
  subst E
  let k := 27*(a:ℝ)*w*z*s*t + D^4
  have pos : 0 < k := by unfold k; positivity
  have same : (s-t)*k = 0 := by
    calc
      _ = t * Curve.residual a w z D s - s * Curve.residual a w z D t := by
        unfold Curve.residual k
        ring
      _ = 0 := by rw [r,u,mul_zero,mul_zero,sub_zero]
  exact ⟨rfl,sub_eq_zero.mp ((mul_eq_zero.mp same).resolve_right pos.ne')⟩

theorem realD {a x y z w : Nat} (u : Domain a x y z w) :
    let d := invariantD a x y z
    ∃ D : ℝ, (d:ℝ) ≤ D ∧ D ≤ ((d+1:Nat):ℝ) ∧ Curve.residual a x z D y = 0 := by
  obtain ⟨hd,_,_,lo,hi⟩ := bracketD u
  let d := invariantD a x y z
  have lower := posSign hd lo
  have upper := negSign (Nat.succ_pos d) hi.le
  have c : Continuous (fun D : ℝ => -Curve.residual a x z D y) := by unfold Curve.residual; fun_prop
  have ord : (d:ℝ) ≤ ((d+1:Nat):ℝ) := by exact_mod_cast Nat.le_succ d
  obtain ⟨D,⟨p,q⟩,eq⟩ := intermediate_value_Icc ord c.continuousOn
    (show (0:ℝ) ∈ Set.Icc (-Curve.residual a x z d y) (-Curve.residual a x z (↑(d+1:Nat)) y)
      from ⟨neg_nonpos.mpr lower,neg_nonneg.mpr upper⟩)
  exact ⟨D,p,q,neg_eq_zero.mp eq⟩

private theorem shifted {a x y z w : Nat} {D : ℝ} (hx : x ≤ w)
    (pos : 0 < D) (root : Curve.residual a x z D y = 0) : 0 ≤ Curve.residual a w z D y := by
  let L := fun (t : Nat) => (a:ℝ)*(t+y+z)+D-a*D
  let P := fun (t : Nat) => (27:ℝ)*t*y*z
  have eq (t : Nat) : Curve.residual a t z D y = L t * P t - D^4 := by
    unfold Curve.residual L P
    ring
  rw [eq,sub_eq_zero] at root
  have l : 0 ≤ L x := by
    by_contra! neg
    have h := mul_nonpos_of_nonpos_of_nonneg neg.le (show 0 ≤ P x by unfold P; positivity)
    rw [root] at h
    exact (pow_pos pos 4).not_ge h
  rw [eq,sub_nonneg,← root]
  have le : (x:ℝ) ≤ w := by exact_mod_cast hx
  have step : L x ≤ L w := by unfold L; gcongr
  apply mul_le_mul step _ (by unfold P; positivity) (l.trans step)
  unfold P
  gcongr

-- Keep the true post-trade coordinate in [v,min(y,v+1+R(y))].
theorem exactPoints {a x y z w : Nat} (u : Domain a x y z w) :
    let r := answer a x y z w
    ∃ D s : ℝ, 0 < D ∧ (r.d:ℝ) ≤ D ∧ D ≤ r.d+1 ∧
      Curve.residual a x z D y = 0 ∧ Curve.residual a w z D s = 0 ∧
      (r.v:ℝ) ≤ s ∧ s ≤ y ∧ s ≤ (r.v:ℝ)+1+radius y := by
  let d := invariantD a x y z
  let v := virtual a w y z d
  obtain ⟨hd,_,room,lo,_⟩ := bracketD u
  obtain ⟨D,dl,dh,root⟩ := realD u
  have pos : 0 < (d:ℝ) := by exact_mod_cast hd
  have dp := pos.trans_le dl
  have cap : y ≤ 0+2^108 := by have h := u.right; unfold Guard.cap at h; omega
  let f := fun t => decide (product a w t z d < d^4)
  have top : d^4 ≤ product a w y z d := lo.trans (monotone u.input le_rfl)
  have b := bracket f 108 0 y u.out cap (by simp [f,product,d,hd]) (by simp [f,top])
  simp only [f,decide_eq_true_eq,decide_eq_false_iff_not,not_lt] at b
  obtain ⟨_,lt,low,high⟩ := b
  change v < y at lt
  change product a w v z d < d^4 at low
  change d^4 ≤ product a w (v+1) z d at high
  have L := (falling u.ann w v z pos.le dl).trans (negSign hd low.le)
  let t := min y (v+1+radius y)
  have H : 0 ≤ Curve.residual a w z D t := by
    unfold t
    rcases le_total y (v+1+radius y) with left|right
    · rw [min_eq_left left]
      exact shifted u.input dp root
    · rw [min_eq_right right]
      have p := upperStep high room right (Nat.succ_pos v)
      exact (posSign (Nat.succ_pos d) p).trans (falling u.ann w _ z dp.le dh)
  have le : (v:ℝ) ≤ t := by exact_mod_cast (show v ≤ t by unfold t; omega)
  obtain ⟨s,sl,sh,eq⟩ := Curve.witness _ _ _ _ _ _ le L H
  have h1 : (t:ℝ) ≤ y := by exact_mod_cast (min_le_left y (v+1+radius y))
  have h2 : (t:ℝ) ≤ (v:ℝ)+1+radius y := by exact_mod_cast (min_le_right y (v+1+radius y))
  rw [Nat.cast_add,Nat.cast_one] at dh
  exact ⟨D,s,dp,dl,dh,root,eq,sl,sh.trans h1,sh.trans h2⟩

-- Both rounding conventions have the same bound, in normalized units.
theorem exactAmount {v y n u f : Nat} {s : ℝ} (lt : v+1 ≤ y)
    (sl : (v:ℝ) ≤ s) (sh : s ≤ (v:ℝ)+1+radius y) (hf : f ≤ Curve.feeBase)
    (rounded : |(n:ℝ)*u - net f*↑(y-v-1)| ≤ (u:ℝ)) :
    |(n:ℝ)*u - net f*((y:ℝ)-s)| ≤ (u:ℝ)+radius y := by
  have sum : ((y-v-1:Nat):ℝ) + v + 1 = y := by
    exact_mod_cast (show y-v-1+v+1=y by omega)
  have lower : (1:ℝ) ≤ radius y := by
    exact_mod_cast (show 1 ≤ radius y by unfold radius; omega)
  have diff : |((y-v-1:Nat):ℝ)-((y:ℝ)-s)| ≤ (radius y:ℝ) := by
    rw [abs_le]
    constructor <;> linarith only [sl,sh,sum,lower]
  have h : (f:ℝ) ≤ 10^10 := by exact_mod_cast hf
  have lo : 0 ≤ net f := by unfold net; linarith
  have hi : net f ≤ 1 := by unfold net; linarith [Nat.cast_nonneg (α := ℝ) f]
  have bounds := (mul_le_mul_of_nonneg_left diff lo).trans
    (mul_le_of_le_one_left (Nat.cast_nonneg _) hi)
  rw [← abs_of_nonneg lo,← abs_mul,mul_sub,abs_le] at bounds
  rw [abs_le] at rounded ⊢
  constructor <;> linarith only [rounded,bounds]

-- Fee and denomination are applied mathematically to the virtual coordinate
-- returned by the code. The code itself takes only the five input words.
theorem idealFromBytes (e : AMM.Frame) (store : AMM.Store)
    (size : e.d.size = 160) (value : e.d.value = 0) (dom : VM.params e.d)
    {u fee : Nat} (hu : 0 < u) (hf : fee ≤ Curve.feeBase) :
    let a := e.d.load 0
    let x := e.d.load 32
    let y := e.d.load 64
    let z := e.d.load 96
    let w := e.d.load 128
    ∃ (d v : Nat) (D s : ℝ),
      VM.invoke e store = .ok store [d,v] [] ∧ 0 < D ∧ (d:ℝ) ≤ D ∧ D ≤ d+1 ∧
      0 ≤ s ∧ s ≤ y ∧ Curve.residual a x z D y = 0 ∧ Curve.residual a w z D s = 0 ∧
      let g := y-v-1
      let ideal := net fee*((y:ℝ)-s)
      |(Curve.paid g fee u:ℝ)*u - ideal| ≤ (u:ℝ)+radius y ∧
      |(_root_.Curve.quote g fee u:ℝ)*u - ideal| ≤ (u:ℝ)+radius y := by
  obtain ⟨run,_,lt⟩ := VM.fromPC0 e store size value dom
  obtain ⟨D,s,dp,dl,dh,before,after,sl,sy,sh⟩ := exactPoints dom
  refine ⟨_,_,D,s,run,dp,dl,dh,(Nat.cast_nonneg _).trans sl,sy,before,after,?_,?_⟩
  · exact exactAmount lt sl sh hf (roundFee _ _ _ hf hu)
  · exact exactAmount lt sl sh hf (roundView hf hu (Curve.quote_correct _ _ _ hu hf).2.2)

theorem millionExact (y : Nat) (hy : y ≤ 10^24) : radius y ≤ 867365 := by
  unfold radius
  omega
end Proof.Search
