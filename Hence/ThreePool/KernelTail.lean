import Hence.ThreePool.StaticTail
import Hence.World.TailBlocks

namespace Hence.ThreePool
open World.Execution.Tail
set_option maxHeartbeats 160000000
set_option maxRecDepth 64000

private def planForTails : Blocks.Plan := by_elab
  return Lean.toExpr (Blocks.propose Graph.plain code (IR.FixedEntry.sites rows))

theorem kernelTail : IR.FixedEntry.TailIndependent code DSL.ThreePool.abi.methods := by
  apply entries.suffixes
  apply Blocks.bodies Graph.plain_sound planForTails (by decide +kernel)
  unfold planForTails
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

end Hence.ThreePool
