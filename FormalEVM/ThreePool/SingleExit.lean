import FormalEVM.IR.Auto.Remote.Indexed
import FormalEVM.ThreePool.SingleReplay
import FormalEVM.ThreePool.SingleWrite

namespace FormalEVM.ThreePool
open IR.Auto.FrameProof.Remote IR.Auto.FrameProof.Remote.Sequence DSL.ThreePool DSL.ThreePool.Math
set_option maxHeartbeats 34000000
set_option maxRecDepth 64000

theorem singleAdmitted : ∀ n, n < 3 → singleCase n := by
  replay_view_index singleBody storage with [singleWords,ampWords,Triple.Fits]
    trace_rules [amplifier,invariantD,Math.invariantKernel,ThreePool.solveY,Math.reserveKernel]
    model [Pool.one,Pool.amp,Pool.supply,Assets.read,Assets.totalSupply]
    arith_rules single [single,norm,lpRate,perCoin,mulDiv,getYD,Triple.get,unit,rate,
      charge,precision,feeDenominator]

theorem singleViewed : singleSet code plan := singleOfMachine singleAdmitted

theorem singleWriteAdmitted : ∀ n, n < 3 → singleWriteCase n := by
  replay_write_index Pool.killed using singleWriteBody storage
    with [singleWriteWords,ampWords,remoteWords,Triple.Fits]
    trace_rules [amplifier,invariantD,Math.invariantKernel,ThreePool.solveY,Math.reserveKernel]
    model [Pool.one,Pool.amp,Pool.supply,Assets.read,Assets.totalSupply]
    arith_rules single [single,norm,lpRate,perCoin,mulDiv,getYD,Triple.get,unit,rate,
      charge,precision,feeDenominator]
    post_rules [Pool.redeem,Assets.redeem,Pool.pay,Assets.move,Assets.transfer,emit,
      Events.withdrawOne,Triple.set,Triple.get]

theorem singleRemoved : singleWriteSet code plan := singleWriteOfMachine singleWriteAdmitted

end FormalEVM.ThreePool
