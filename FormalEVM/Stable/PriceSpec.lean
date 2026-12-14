import FormalEVM.Stable.Scratch
import FormalEVM.Stable.Code
import FormalEVM.Stable.Arithmetic
import FormalEVM.DSL.Examples.StableAccounting
import FormalEVM.Proof.Segments

namespace FormalEVM.Stable
open EVM DSL.Examples.StableMath

def priceStart (x y z dx input output px py unitOut : Nat) : EVM.Frame :=
  ⟨if dx < cap then 707 else 1080, if dx < cap then [dx] else [],
   scratch [x,y,z,0,input,output,px,py,unitOut]⟩

def PriceResult (i : Input) (e : Storage.Env) (s : Storage.State)
    (x y z dx input output px py unitOut v : Nat) : Prop :=
  let paid := payout (y-v) unitOut
  let charge := admin (y-v) unitOut
  let u := if dx < cap then x+dx else 0
  ∃ cost, if read 32 (i.data.drop 36) ≤ paid then
    ∃ dl tail, Storage.Plain code i e (priceStart x y z dx input output px py unitOut) s cost
      ⟨1129,[0,1],scratch ([x,y,z,dl,input,output,px,py,unitOut,paid,u,charge] ++ tail)⟩ s
  else ∃ mem, Storage.Plain code i e (priceStart x y z dx input output px py unitOut) s cost
      ⟨54,[paid],mem⟩ s

def PriceTheorem : Prop :=
  ∀ (i : Input) (e : Storage.Env) (s : Storage.State)
    {x y z dx input output px py unitOut d v : Nat},
    0 < x → 0 < y → 0 < z → x ≤ reserveMax → y ≤ reserveMax → z ≤ reserveMax →
    2*unitOut < modulus → solveD x y z = some d → solveY (x+dx) z d = some v →
    PriceResult i e s x y z dx input output px py unitOut v

end FormalEVM.Stable
