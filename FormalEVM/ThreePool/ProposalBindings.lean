import FormalEVM.IR.Auto.UpdateReplay
import FormalEVM.ThreePool.Bindings

namespace FormalEVM.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool
set_option maxHeartbeats 3600000
set_option maxRecDepth 64000

def proposalSet (c : Bytes) (p : Bucket.Plan) : Prop :=
  (pick methods scheduled).length = scheduled.length ∧
    ∀ d ∈ pick methods scheduled, WidthGuard.Linked c p (Eventful.Ready (Words storage) storage)
      (Eventful.Agrees Events.all storage) d

theorem proposalEventsOf {c : Bytes} {p : Bucket.Plan} {rows : List FixedEntry.Row} {labels : List Nat}
    (ts : List WidthGuard.Trace)
    (entries : FixedEntry.Checked c p abi.methods rows)
    (destinations : jumpdests c = labels)
    (paths : FrameProof.verifyWith WidthGuard.check c p labels
      (pick methods scheduled) (pick tags scheduled) ts = true)
    (lifted : obligations (WidthGuard.Implements (Eventful.Ready (Words storage) storage) (Eventful.Agrees Events.all storage))
      (pick methods scheduled) ts) : proposalSet c p :=
  Update.certifySelected scheduled ts entries destinations allTags (by decide +kernel) paths lifted

end FormalEVM.ThreePool
