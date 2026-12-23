import Hence.Core.Math.Tangent
import Hence.Core.Math.Shrink

/-!
Integer Newton iteration from above for `p x ≤ m*x + c`.

The loop is `while p x > m*x + c do x := x - d`. The exit test is the exact
constraint, so the result is the exact maximum whatever the quality of `d`.
The quality only determines the number of rounds.
-/
namespace Hence.Core.Math
open Poly

namespace Convex
variable {f : Convex} {x z u k W : Nat}

theorem not_below : ¬ f.Below x ↔ f.m*x + f.c < eval f.p x := Nat.not_le

theorem slope_gt (zero : eval f.p 0 ≤ f.c) (out : ¬ f.Below x) : f.m < deriv f.p x := by
  have t := tangent f.p x 0
  have o := not_below.mp out
  rw [Nat.mul_zero,Nat.add_zero] at t
  exact Nat.lt_of_mul_lt_mul_right (a := x) (by omega)

theorem slope_pos (zero : eval f.p 0 ≤ f.c) (out : ¬ f.Below x) : 0 < f.slope x :=
  Nat.sub_pos_of_lt (slope_gt zero out)

/-- No feasible point is passed by the exact Newton decrement. -/
theorem reach (zero : eval f.p 0 ≤ f.c) (out : ¬ f.Below x) (h : f.Below z) :
    z*f.slope x + f.gap x ≤ x*f.slope x := by
  have t := tangent f.p x z
  have o := not_below.mp out
  have s := slope_gt zero out
  unfold Below at h
  unfold slope gap
  obtain ⟨M,e⟩ := Nat.exists_eq_add_of_lt s
  obtain ⟨G,g⟩ := Nat.exists_eq_add_of_lt o
  rw [e] at t ⊢
  rw [g] at t ⊢
  rw [show f.m+M+1-f.m = M+1 by omega,show f.m*x+f.c+G+1-(f.m*x+f.c) = G+1 by omega]
  grind

theorem below_down (zero : eval f.p 0 ≤ f.c) : Down f.Below := by
  intro a b le h
  apply Classical.byContradiction
  intro out
  have r := reach zero out h
  have := Nat.mul_le_mul_right (f.slope a) le
  have o := not_below.mp out
  unfold gap at r
  omega

/-- Linear rate: one step covers at least `1/k` of the distance. -/
theorem linear (hk : 1 ≤ k) (deg : f.p.length ≤ k+1) (zero : eval f.p 0 ≤ f.c)
    (out : ¬ f.Below z) : u*f.slope (z+u) ≤ k*f.gap (z+u) := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  have o := not_below.mp out
  have mono := eval_mono f.p (Nat.le_add_right z u)
  unfold slope gap
  rcases f with ⟨p,m,c⟩
  dsimp only at *
  cases p with
  | nil => simp [eval] at o
  | cons b q =>
    have h := growth_tail b q (j := j) (by simpa using deg) z u
    have tail : m ≤ eval q z := by
      simp only [eval,Nat.zero_mul,Nat.add_zero] at zero o
      apply Nat.le_of_lt
      exact Nat.lt_of_mul_lt_mul_left (a := z) (by rw [Nat.mul_comm z m]; omega)
    have up : m*(z+u)+c ≤ eval (b::q) (z+u) ∨ eval (b::q) (z+u) < m*(z+u)+c := by omega
    have s := Nat.mul_le_mul_left u (Nat.mul_le_mul_left j tail)
    generalize eval q z = v at *
    generalize eval (b::q) z = E at *
    generalize eval (b::q) (z+u) = F at *
    generalize deriv (b::q) (z+u) = d at *
    by_cases le : d ≤ m
    · simp [Nat.sub_eq_zero_of_le le]
    obtain ⟨M,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le le)
    rw [Nat.add_sub_cancel_left]
    have key : (j+1)*(m*(z+u)+c) + u*M ≤ (j+1)*F := by
      have o' := Nat.mul_le_mul_left (j+1) (Nat.le_of_lt o)
      grind
    rw [Nat.mul_sub]
    omega

/-- Removing the common part of the two linear terms changes neither excess nor slope. -/
def cancel (f : Convex) : Convex :=
  match f.p with
  | a :: b :: q => ⟨a :: (b-f.m) :: q,f.m-b,f.c⟩
  | _ => f

theorem cancel_spec (f : Convex) (x : Nat) :
    eval f.cancel.p x + f.m*x = eval f.p x + f.cancel.m*x ∧
    deriv f.cancel.p x + f.m = deriv f.p x + f.cancel.m ∧
    f.cancel.c = f.c ∧ f.cancel.p.length = f.p.length ∧ eval f.cancel.p 0 = eval f.p 0 := by
  rcases f with ⟨p,m,c⟩
  rcases p with _ | ⟨a,_ | ⟨b,q⟩⟩
  · simp [cancel]
  · simp [cancel]
  · simp only [cancel,eval,deriv,List.length_cons,Nat.zero_mul,Nat.add_zero,and_true]
    rcases Nat.le_total b m with h | h
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
      simp only [Nat.sub_eq_zero_of_le h,Nat.add_sub_cancel_left]
      constructor <;> grind
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
      simp only [Nat.sub_eq_zero_of_le h,Nat.add_sub_cancel_left]
      constructor <;> grind

private theorem square_slope (b : Nat) (q : List Nat) (x : Nat) :
    2*(eval (b::0::q) x) ≤ x*deriv (b::0::q) x + 2*b := by
  simp only [eval,deriv]
  have : 0 ≤ x*x*(x*deriv q x) := Nat.zero_le _
  grind

/-- Factor of the quadratic error term. A subtracted linear term can cost a factor of two. -/
def order (f : Convex) (k : Nat) : Nat := if f.m = 0 then k-1 else 2*(k-1)

/-- Quadratic convergence, relative to the size of the root. -/
theorem quadratic_order (hk : 1 ≤ k) (deg : f.p.length ≤ k+1) (zero : eval f.p 0 ≤ f.c)
    (out : ¬ f.Below z) :
    2*(z+u)*(u*f.slope (z+u)) ≤ 2*(z+u)*f.gap (z+u) + order f k*(u*u)*f.slope (z+u) := by
  have down := below_down zero
  have out' : ¬ f.Below (z+u) := fun h => out (down _ _ (Nat.le_add_right _ _) h)
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  have o := not_below.mp out
  have o' := not_below.mp out'
  have s := slope_gt zero out'
  obtain ⟨M,hM⟩ := Nat.exists_eq_add_of_lt s
  obtain ⟨G,hG⟩ := Nat.exists_eq_add_of_lt o'
  have eM : f.slope (z+u) = M+1 := by unfold slope; omega
  have eG : f.gap (z+u) = G+1 := by unfold gap; omega
  -- The core estimate in terms of a bound on the full derivative.
  have core : ∀ r, r*(M+1) ≥ j*deriv f.p (z+u) →
      2*(z+u)*(u*(M+1)) ≤ 2*(z+u)*(G+1) + r*(u*u)*(M+1) := by
    intro r hr
    have c := curvature f.p (k := j) (by omega) z u
    have hr := Nat.mul_le_mul_left (u*u) hr
    rw [hG,hM] at c
    rw [hM] at hr
    have o := Nat.mul_le_mul_left (2*(z+u)) (Nat.le_of_lt o)
    grind
  rw [eM,eG]
  unfold order
  by_cases hm : f.m = 0
  · rw [ite_eq_left hm]
    exact core j (by rw [hM,hm]; simp)
  rw [ite_eq_right hm]
  -- Cancel the common linear part first.
  let g := f.cancel
  obtain ⟨ev,dv,cc,len,z0⟩ := cancel_spec f (z+u)
  obtain ⟨ez,_,_,_,_⟩ := cancel_spec f z
  have dg : deriv g.p (z+u) = g.m+M+1 := by change deriv f.cancel.p _ = f.cancel.m+M+1; omega
  have slopes : j*deriv g.p (z+u) ≤ 2*j*(M+1) := by
    suffices deriv g.p (z+u) ≤ 2*(M+1) by
      have := Nat.mul_le_mul_left j this
      grind
    rcases Nat.eq_zero_or_pos g.m with z' | pos
    · omega
    -- Here the linear coefficient is zero, so the slope is at least twice the secant.
    have shape : ∃ b q, g.p = b::0::q := by
      rcases f with ⟨p,m,c⟩
      rcases p with _ | ⟨a,_ | ⟨b,q⟩⟩
      · simp [eval] at o
      · simp only [eval,Nat.mul_zero,Nat.add_zero] at o zero
        omega
      · refine ⟨a,q,?_⟩
        have : 0 < m-b := pos
        change a::(b-m)::q = _
        rw [show b-m = 0 by omega]
    obtain ⟨b,q,hp⟩ := shape
    have sq := square_slope b q (z+u)
    have b0 : b ≤ f.c := by
      have : eval g.p 0 = b := by rw [hp]; simp [eval]
      have : eval g.p 0 = eval f.p 0 := z0
      omega
    rw [← hp,dg] at sq
    have big : g.m*(z+u)+f.c < eval g.p (z+u) := by
      change f.cancel.m*(z+u)+f.c < eval f.cancel.p (z+u)
      omega
    have lt : 2*(g.m*(z+u)) < (z+u)*(g.m+M+1) := by omega
    have : 2*g.m < g.m+M+1 := by
      apply Nat.lt_of_mul_lt_mul_left (a := z+u)
      grind
    omega
  have c := curvature g.p (k := j) (by change f.cancel.p.length ≤ j+2; omega) z u
  have hr := Nat.mul_le_mul_left (u*u) slopes
  have evz : g.m*z + f.c < eval g.p z := by
    change f.cancel.m*z + f.c < eval f.cancel.p z
    omega
  have evx : eval g.p (z+u) = g.m*(z+u)+f.c+G+1 := by
    change eval f.cancel.p (z+u) = f.cancel.m*(z+u)+f.c+G+1
    omega
  have o := Nat.mul_le_mul_left (2*(z+u)) (Nat.le_of_lt evz)
  rw [evx,dg] at c
  rw [dg] at hr
  grind

theorem quadratic {K : Nat} (hK : order f k ≤ K) (hk : 1 ≤ k) (deg : f.p.length ≤ k+1)
    (zero : eval f.p 0 ≤ f.c) (out : ¬ f.Below z) :
    2*(z+u)*(u*f.slope (z+u)) ≤ 2*(z+u)*f.gap (z+u) + K*(u*u)*f.slope (z+u) :=
  Nat.le_trans (quadratic_order hk deg zero out)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK)) _)

/-- One acceptable round shrinks the distance as counted by `shrink`. -/
theorem round {d L K : Nat} (hK : order f k ≤ K) (hk : 1 ≤ k) (deg : f.p.length ≤ k+1) (zero : eval f.p 0 ≤ f.c)
    (hW : 0 < W) (out : ¬ f.Below z) (hL : 0 < L) (low : L ≤ z) (good : f.Good W (z+u) d) :
    u - d ≤ shrink k K W L u := by
  have out' : ¬ f.Below (z+u) := fun h => out (below_down zero _ _ (Nat.le_add_right _ _) h)
  have pos := slope_pos zero out'
  have lin := linear (u := u) hk deg zero out
  have quad := quadratic (u := u) hK hk deg zero out
  have fast := good.fast
  have hd := good.pos
  generalize f.slope (z+u) = M at *
  generalize f.gap (z+u) = G at *
  unfold shrink
  by_cases big : u ≤ d
  · rw [Nat.sub_eq_zero_of_le big]
    exact Nat.zero_le _
  have first : u*W/(k*(W+1)) ≤ d+1 := by
    apply Nat.div_le_of_le_mul
    apply Nat.le_of_mul_le_mul_right (c := M) _ pos
    have a := Nat.mul_le_mul_right W lin
    have b := Nat.mul_le_mul_left k fast
    grind
  have second : u-d-1 ≤ u*(K*u*W + 2*(L+u))/(2*(L+u)*W) := by
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hW)]
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_not_le big)
    rw [show d+v+1-d-1 = v by omega]
    -- The estimate at the true point.
    have key : 2*(z+(d+v+1))*(v*W) ≤ (d+v+1)*(K*(d+v+1)*W + 2*(z+(d+v+1))) := by
      apply Nat.le_of_mul_le_mul_right (c := M) _ pos
      have a := Nat.mul_le_mul_right W quad
      have b := Nat.mul_le_mul_left (2*(z+(d+v+1))) fast
      have e : 0 ≤ 2*(z+(d+v+1))*(v*M) := Nat.zero_le _
      grind
    rcases Nat.le_total (v*W) (d+v+1) with small | large
    · have := Nat.mul_le_mul_left (2*(L+(d+v+1))) small
      have e : 0 ≤ (d+v+1)*(K*(d+v+1)*W) := Nat.zero_le _
      grind
    · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le large
      obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le low
      have e : 0 ≤ 2*y*r := Nat.zero_le _
      have a : 2*(L+(d+v+1))*(v*W) = 2*(L+(d+v+1))*(d+v+1+r) := by rw [hr]
      rw [hr] at key
      grind
  exact Nat.le_min.mpr ⟨by omega,Nat.le_min.mpr ⟨by omega,by omega⟩⟩

end Convex
end Hence.Core.Math
