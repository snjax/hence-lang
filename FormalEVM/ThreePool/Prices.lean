import FormalEVM.ThreePool.QuoteBindings
import FormalEVM.ThreePool.QuoteHints
import FormalEVM.ThreePool.Entry
import FormalEVM.IR.Auto.OffsetQuery

namespace FormalEVM.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool DSL.ThreePool.Math Math.Quote
set_option maxHeartbeats 8000000
set_option maxRecDepth 64000

theorem quotePaths : verifyWith Query.check code plan (jumpdests code)
    (pick methods quoteRows) (pick tags quoteRows) quoteReads = true := by
  rw [destinations]
  verify_query_paths

theorem quoteMeaning : obligations (Query.Implements (Eventful.Ready quoteWords storage)
    (fun _ _ => quoteSlots)) (pick methods quoteRows) quoteReads := by
  replay_views [ampWords,quoteWords,Triple.Fits]
    using [storage,dyKernel,underlyingKernel,amplifier,package,Chain.kernel,quoteArgs,domain,Math.Quote.valid]
    model [wireQuote,Pool.amp,quoteSlots]

theorem prices : quotes code plan :=
  quotesOf quoteReads entries rfl quotePaths quoteMeaning

end FormalEVM.ThreePool
