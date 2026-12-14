import FormalEVM.ThreePool.QuoteBindings
import FormalEVM.ThreePool.QuoteHints
import FormalEVM.ThreePool.Entry
import FormalEVM.IR.Auto.OffsetQuery

namespace FormalEVM.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool DSL.ThreePool.Math Math.Quote
set_option maxHeartbeats 8000000
set_option maxRecDepth 64000

theorem prices : quotes code plan :=
  quotesOf quoteReads entries destinations (by verify_query_paths) (by
    replay_views [ampWords,quoteWords,Triple.Fits]
      using [storage,dyKernel,underlyingKernel,amplifier,package,Chain.kernel,quoteArgs,domain,Math.Quote.valid]
      model [wireQuote,Pool.amp,quoteSlots])

end FormalEVM.ThreePool
