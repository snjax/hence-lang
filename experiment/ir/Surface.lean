import ir.Counterexample

namespace IR.Pool
open Curve3Pool Curve3Pool.Precision
set_option maxHeartbeats 5000000
set_option maxRecDepth 45000

-- Allow the implementation to choose ANY common mathematical D.
def allows (x y z dx fee q : Nat) (ε : Tolerance) : Prop :=
  ∃ d v gross, trade 6000 x y z (x+dx) v z d ε ∧
    gross+v+1 = y ∧ get_dy gross fee 1 q

theorem oneLess : allows (10^24) (10^24) (10^24) (9190*10^18) 4000000 observed ⟨1,0⟩ := by
  refine ⟨3*10^24-1,answer,10^24-answer-1,⟨?_,?_,by decide⟩,by decide,?_⟩
  · exact (criterion (by decide) (by decide)).mp (by decide +kernel)
  · exact (criterion (by decide) (by decide)).mp (by decide +kernel)
  · unfold get_dy
    decide +kernel

namespace Skew
abbrev x := 1000000000000000000000000
abbrev y := 1000467000000000000000000
abbrev dx := 11994 * 10^18
abbrev d0 := 3000466999963679419260000
abbrev v0 := 988473069080510167992715
abbrev quoted := 11989133347122036074482

theorem decreasing (u z t : ℝ) (hu : 0 ≤ u) (hz : 0 ≤ z) (ht : 0 ≤ t)
    {a b : Nat} (le : a ≤ b) :
    Curve.residual 6000 u z b t ≤ Curve.residual 6000 u z a t := by
  have ab : (a:ℝ) ≤ b := by exact_mod_cast le
  have pow := pow_le_pow_left₀ (Nat.cast_nonneg _) ab 4
  have pos := mul_nonneg (sub_nonneg.mpr ab) (show 0 ≤ 27*u*t*z by positivity)
  unfold Curve.residual
  linarith only [pow,pos]

theorem pre {d : Nat} (p : surface 6000 x y x d ⟨1,0⟩) : d0 ≤ d := by
  obtain ⟨r,hr,root,ok⟩ := p
  norm_num [Tolerance.accepts,y,abs_le] at ok
  have bound : 1000466999999999999999999 ≤ r := by linarith
  have hn : 0 < d := by
    by_contra h
    rw [Nat.eq_zero_of_not_pos h] at root
    norm_num [Curve.residual,x] at root
    rcases root with a | a <;> linarith
  by_contra bad
  have s := (signs hn hr root 1000466999999999999999999 (by norm_num)).1.mpr bound
  have m := decreasing x x 1000466999999999999999999 (by positivity) (by positivity)
    (by positivity) (show d ≤ d0-1 from Nat.le_sub_one_of_lt (Nat.lt_of_not_ge bad))
  have imp := m.trans s
  norm_num [Curve.residual,x,d0] at imp

theorem post {d : Nat} (hd : d0 ≤ d) (p : surface 6000 (x+dx) v0 x d ⟨1,0⟩) : False := by
  obtain ⟨r,hr,root,ok⟩ := p
  norm_num [Tolerance.accepts,v0,abs_le] at ok
  have bound : r ≤ 988473069080510167992716 := by linarith
  have hn := Nat.lt_of_lt_of_le (by decide : 0 < d0) hd
  have s := (signs hn hr root 988473069080510167992716 (by norm_num)).2.mpr bound
  have m := decreasing ((x+dx : Nat):ℝ) x 988473069080510167992716
    (by positivity) (by positivity) (by positivity) hd
  have imp := s.trans m
  norm_num [Curve.residual,x,dx,d0] at imp

theorem noWitness : ¬ allows x y x dx 4000000 quoted ⟨1,0⟩ := by
  rintro ⟨d,v,g,t,sum,fee⟩
  have hv : v = v0 := by
    change quoted + 4000000 * (g / 1) / 10000000000 = g / 1 at fee
    simp only [Nat.div_one,quoted] at fee
    unfold y at sum
    unfold v0
    omega
  subst v
  exact post (pre t.1) t.2.1

theorem two : allows x y x dx 4000000 quoted ⟨2,0⟩ := by
  refine ⟨d0,v0,y-v0-1,⟨?_,?_,by decide⟩,by decide,?_⟩
  · exact (criterion (by decide) (by decide)).mp (by decide +kernel)
  · exact (criterion (by decide) (by decide)).mp (by decide +kernel)
  · unfold get_dy
    decide +kernel
end Skew
end IR.Pool
