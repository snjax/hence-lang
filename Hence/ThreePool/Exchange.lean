import Hence.IR.Auto.Remote.Sequence.Indexed
import Hence.ThreePool.TradeDenied
import Hence.ThreePool.QuoteBindings

namespace Hence.ThreePool
open IR.Auto.FrameProof.Remote.Sequence DSL.ThreePool DSL.ThreePool.Math
set_option maxHeartbeats 30000000
set_option maxRecDepth 64000

theorem exchangeBlocks (b : Triple) (amp fee admin i j received : Nat) :
    exchange b amp fee admin i j received = (do
      let g ← Math.Quote.amount false b amp i j received
      let f ← charge g fee
      let dy ← payout j (← sub g f)
      let retained ← payout j (← charge f admin)
      return (dy,retained)) := by
  simp only [exchange,Math.Quote.amount,bind_assoc]

theorem tradeAdmitted : ∀ u v, distinct 3 u v → tradeCase u v := by
  unfold tradeCase
  split_pairs
  all_goals
    replay_indexed Pool.killed using tradeBodies storage
      with [tradeWords,ampWords,remoteWords,Triple.Fits]
      trace_rules [amplifier,tradeKernel,tradeDomain,tradeArgs,IR.Auto.FrameProof.Chain.kernel,Math.Quote.valid]
      model [Pool.amp,Pool.collect,Pool.funds,Assets.read,Assets.move,Assets.transferFrom,
        Assets.balanceOf]
      arith_rules exchange [exchangeBlocks,Math.mulDiv,Math.unit,Math.rate,Math.precision,
        Math.Triple.get,Math.charge,Math.payout,Math.feeDenominator]
      post_rules [Pool.pay,Assets.move,Assets.transfer,emit,DSL.Fixed.Event.named,Math.Triple.set,Math.Triple.get]

theorem swapped : tradeSet code plan := tradeOfMachine tradeRejected tradeAdmitted

end Hence.ThreePool
