import FormalEVM.ThreePool.Quotes
import FormalEVM.ThreePool.TradeKernel

namespace ChainLimit
open FormalEVM IR.Auto.FrameProof IR.Checked ThreePool

-- Prices must be exposed by the packaged kernels, not just their source plans.
#guard [dyKernel,underlyingKernel,tradeKernel].all fun k =>
  match k.limit, invariantD.limit, solveY.limit with
  | some total, some d, some y => total > d + y
  | _, _, _ => false

-- The same certified solver without its optional cost certificate prevents
-- pricing the enclosing chain, even behind a priced call and a jump.
private def unpriced : Kernel :=
  ThreePool.Math.invariantKernel (ThreePool.Math.Auto.valid invUpdate) checkInv

private def nested (k : Kernel) : Chain :=
  .call tradeKernel 5 (.go 1 10 [.push 10] (.call k 12 (.exit 1 [])))

#guard (nested unpriced).limit reject == none
#guard (nested invariantD).limit reject == do
  return (← tradeKernel.limit) + 1 + 3 + 8 + (← invariantD.limit) + 1 + 11

-- A zero divisor skips the literal, jump and whole continuation. The
-- input-independent cap stays valid for either outcome.
private def step : List Op := [.bin .div,.push 10]
#guard Ops.run step [5,0] == none
#guard Ops.gas reject step [5,0] < Ops.limit reject step
#guard Ops.gas reject step [5,1] == Ops.limit reject step
#guard (Chain.go 2 10 step (.exit 1 [])).limit reject ==
  some (1 + Ops.gas reject step [5,1] + 8 + 1 + 11)

end ChainLimit
