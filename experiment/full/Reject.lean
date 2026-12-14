import full.Artifact

namespace Proof.Reject
open IR IR.Pool Proof.Artifact
set_option maxRecDepth 500000
set_option maxHeartbeats 260000000

def env : View.World :=
  { world with
    input := getDy 1 0 (10^10)
    storage := fun k => if k = hash1 then 10^18 else if k = hash1+1 then 10^11
      else if k = hash1+2 then 1 else world.storage k }

abbrev d := 200521962036052966570
abbrev v := 826297437183475877

theorem rejected : View.invoke decoded env watch 24000 = .revert := by decide +kernel

theorem original : View.invoke rawRows env [6562,7694] 24000 =
    .ok 173633081791397513 [v,d] := by decide +kernel

theorem offSurface : ¬ Proof.Curve.point 6000 (11*10^22) v (10^12) d := by
  rintro ⟨r,hr,root,ok⟩
  rw [Proof.Curve.accurate,abs_of_nonneg hr,abs_le] at ok
  norm_num [v] at ok
  have bound : r ≤ 826297437183475883 := by linarith
  have sign := (Curve3Pool.signs (by decide : 0 < d) hr root 826297437183475883
    (by positivity)).2.mpr bound
  norm_num [Curve.residual,d] at sign

theorem inside : Guard.bounded ⟨6000,d,v,11*10^22,10^12,10^18,10^23⟩ ∧
    Proof.Curve.check 6000 (10^23) (10^18) (10^12) d ∧
    ¬ Proof.Curve.check 6000 (11*10^22) v (10^12) d := by decide +kernel
end Proof.Reject
