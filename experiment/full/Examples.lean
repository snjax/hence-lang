import full.Artifact

namespace Proof.Samples
open IR IR.Pool Proof.Artifact
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000

def pool (w : View.World) : Curve3Pool.Pool
  | .reserve i => w.storage (hash1 + i.val)
  | .shares => 0

def request (w : View.World) : Proof.Curve.Request :=
  ⟨1,0,w.input.load 68,3*w.storage 6,w.storage 2,0,0⟩

-- Both examples that motivated changing the previous tolerance.
-- Calls have no value. Rates, reserves and the fee come from the view model.
def result (w : View.World) (n d v : Nat) :=
  w.input.sig = 0x5e0d443f ∧ w.input.size = 100 ∧ w.input.value = 0 ∧
  w.input.load 4 = 1 ∧ w.input.load 36 = 0 ∧ w.storage 6 = w.storage 7 ∧
  replay w = .ok n [v,0,255,d] ∧
  Proof.Curve.price (pool w) (request w) d v (w.storage hash1-v-1) ∧
  Proof.Curve.quote (pool w) (request w) n

private theorem view (w : View.World) (n d v : Nat)
    (abi : w.input.sig = 0x5e0d443f ∧ w.input.size = 100 ∧ w.input.value = 0 ∧
      w.input.load 4 = 1 ∧ w.input.load 36 = 0 ∧ w.storage 6 = w.storage 7)
    (run : replay w = .ok n [v,0,255,d])
    (hd : d > 0)
    (pre : Proof.Curve.check (request w).ann (Curve3Pool.normalized (pool w) 1)
      (Curve3Pool.normalized (pool w) 0) (Curve3Pool.normalized (pool w) 2) d)
    (post : Proof.Curve.check (request w).ann (Curve3Pool.normalized (pool w) 1 +
      (request w).received * Curve3Pool.unit 1) v (Curve3Pool.normalized (pool w) 2) d)
    (sum : w.storage hash1 - v - 1 + v + 1 = Curve3Pool.normalized (pool w) 0)
    (fee : Curve3Pool.get_dy (w.storage hash1-v-1) (request w).fee (Curve3Pool.unit 0) n) :
    result w n d v := by
  have p : Proof.Curve.price (pool w) (request w) d v (w.storage hash1-v-1) :=
    ⟨by change (1 : Curve3Pool.Coin) ≠ 0; decide,hd,
      Proof.Curve.certified hd pre,Proof.Curve.certified hd post,sum⟩
  obtain ⟨a,b,c,i,j,k⟩ := abi
  exact ⟨a,b,c,i,j,k,run,p,d,v,_,p,fee⟩

theorem equalReserves : result world observed (3*10^24) 990810042210314007019906 := by
  apply view _ _ _ _ (by decide +kernel) balanced <;> first | decide +kernel |
    (unfold Curve3Pool.get_dy; decide +kernel)

theorem unequalReserves : result Skew.env Skew.quoted Skew.d0 Skew.v0 := by
  apply view _ _ _ _ (by decide +kernel) skew <;> first | decide +kernel |
    (unfold Curve3Pool.get_dy; decide +kernel)
end Proof.Samples
