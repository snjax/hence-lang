import Hence.Market.StaticTail
import Hence.World.TailBlocks

namespace Hence.Market
open World.Execution.Tail
set_option maxHeartbeats 160000000
set_option maxRecDepth 64000

private def planForTails : Blocks.Plan := by_elab
  return Lean.toExpr (Blocks.propose Nonempty.target code StaticTail.sites)

theorem kernelTail : IR.GatedService.TailIndependent code DSL.Exchange.Full.program := by
  apply StaticTail.tails
  apply Blocks.bodies Nonempty.transport planForTails (by decide +kernel)
  unfold planForTails
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

end Hence.Market
