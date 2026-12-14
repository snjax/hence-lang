import FormalEVM.ThreePool.Math.Chain
import FormalEVM.ThreePool.ChainHints

namespace FormalEVM.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof IR.Checked DSL.ThreePool.Math Math.Quote
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private theorem rejectTarget : reject ∈ jumpdests code := by
  rw [destinations]
  decide +kernel

theorem dyChecked : dy.check code reject dyPC = true := by
  verify_regions destinations from regionStart using dy, dyPC, Chain.check, Kernel.check,
    label,finish,invariantD,solveY,Math.invariantKernel,Math.reserveKernel

theorem dyFormula (x y z a fee i j dx : Nat) (h : valid i j) :
    dy.eval (getDy ⟨x,y,z⟩ a fee i j dx false) [x,y,z,a,fee,i,j,dx] 40 := by
  replay_chain [dy,invariantD,solveY,Math.invariantKernel,Math.reserveKernel]
  match_price h using [rawDiv,payout]

def dyKernel : Kernel := package false rejectTarget dyChecked dyFormula

theorem underlyingChecked : underlying.check code reject underlyingPC = true := by
  verify_regions destinations from regionStart using underlying, underlyingPC, Chain.check, Kernel.check,
    label,finish,invariantD,solveY,Math.invariantKernel,Math.reserveKernel

theorem underlyingFormula (x y z a fee i j dx : Nat) (h : valid i j) :
    underlying.eval (getDy ⟨x,y,z⟩ a fee i j dx true) [x,y,z,a,fee,i,j,dx] 40 := by
  replay_chain [underlying,invariantD,solveY,Math.invariantKernel,Math.reserveKernel]
  match_price h using [rawUnit,unit]

def underlyingKernel : Kernel := package true rejectTarget underlyingChecked underlyingFormula

end FormalEVM.ThreePool
