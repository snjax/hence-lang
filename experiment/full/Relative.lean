import full.Artifact

namespace Proof.Relative
open IR IR.Pool Proof.Artifact
set_option maxRecDepth 500000
set_option maxHeartbeats 260000000

-- Initial deposit in token units: 1,000,000 DAI, 100,000 USDC and 1 USDT.
def env : View.World :=
  { world with
    input := getDy 1 0 (10^10)
    storage := fun k => if k = hash1+1 then 10^11 else if k = hash1+2 then 10^6
      else world.storage k }

abbrev d := 333790284580098692561896
abbrev v := 953959432372518518631264
abbrev n := 46022151400430488776188

theorem returns : View.invoke decoded env watch 24000 =
    .ok n [v,0,255,d] := by decide +kernel

-- At the D actually returned by the solver, the pre-swap coordinate
-- differs from the positive real root by more than eight units.
theorem needsRelative (r : ℝ) (pos : 0 ≤ r)
    (eq : Curve.residual (6000:Nat) (10^23:Nat) (10^18:Nat) d r = 0) :
    (10:ℝ)^24 + 8 < r ∧ r < (10:ℝ)^24 + 9 := by
  constructor
  · by_contra! h
    have s := (Curve3Pool.signs (by decide : 0 < d) pos eq (10^24+8)
      (by positivity)).2.mpr h
    norm_num [Curve.residual,d] at s
  · by_contra! h
    have s := (Curve3Pool.signs (by decide : 0 < d) pos eq (10^24+9)
      (by positivity)).1.mpr h
    norm_num [Curve.residual,d] at s

def pool : Curve3Pool.Pool
  | .reserve i => env.storage (hash1 + i.val)
  | .shares => 0  -- arbitrary for this view

def req : Proof.Curve.Request := ⟨1,0,env.input.load 68,3*env.storage 6,env.storage 2,0,0⟩

theorem admitted : Guard.valid ⟨6000,d,v,11*10^22,10^18,10^24,10^23⟩ := by decide +kernel

theorem accurateQuote :
    View.invoke decoded env watch 24000 = .ok n [v,0,255,d] ∧ Proof.Curve.quote pool req n := by
  have h := admitted
  simp only [Guard.valid,Bool.and_eq_true] at h
  have hd : 0 < d := by decide
  refine ⟨returns,d,v,10^24-v-1,⟨by decide,hd,Proof.Curve.certified hd h.1.2,
    Proof.Curve.certified hd h.2,by decide +kernel⟩,by unfold Curve3Pool.get_dy; decide +kernel⟩
end Proof.Relative
