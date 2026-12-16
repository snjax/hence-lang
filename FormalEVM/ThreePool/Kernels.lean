import FormalEVM.IR.Auto.Calculations
import FormalEVM.ThreePool.KernelBindings
import FormalEVM.ThreePool.KernelHints
import FormalEVM.ThreePool.Entry
import FormalEVM.IR.Auto.OffsetFlow

namespace FormalEVM.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool
set_option maxHeartbeats 6400000
set_option maxRecDepth 64000

theorem ampPaths : verifyWith Query.check code plan (jumpdests code)
    (pick methods quoteA) (pick tags quoteA) ampReads = true := by
  rw [destinations]
  decide +kernel

theorem ampMeaning : obligations (Query.Implements (Eventful.Ready ampWords storage)
    (fun _ _ => [13,12,11,10])) (pick methods quoteA) ampReads := by
  replay_queries [storage,ampWords,Pool.amp,amplifier]

theorem amplification : ampQuery code plan :=
  ampQueryOf ampReads entries rfl ampPaths ampMeaning

theorem freezePaths : FrameProof.verify code plan (jumpdests code)
    (pick methods freezeA) (pick tags freezeA) ampStops = true := by
  rw [destinations]
  verify_write_paths

theorem freezeMeaning : obligations (Eventful.Implements Events.all ampWords storage)
    (pick methods freezeA) ampStops := by
  replay_events [storage,ampWords,Pool.amp,amplifier,Kernel.eval,modulus,emit]

theorem freeze : ampAction code plan :=
  ampActionOf ampStops entries rfl freezePaths freezeMeaning

theorem schedulePaths : FrameProof.verify code plan (jumpdests code)
    (pick methods changeA) (pick tags changeA) ampChanges = true := by
  rw [destinations]
  verify_write_paths

theorem scheduleMeaning : obligations (Eventful.Implements Events.all ampWords storage)
    (pick methods changeA) ampChanges := by
  replay_calculations [storage,ampWords,Pool.amp,amplifier,Kernel.eval,emit]

theorem schedule : ampChange code plan :=
  ampChangeOf ampChanges entries rfl schedulePaths scheduleMeaning

end FormalEVM.ThreePool
