import FormalEVM.IR.Auto.EventReplay
import FormalEVM.IR.Auto.OffsetGuard
import FormalEVM.ThreePool.Bindings

namespace FormalEVM.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool
set_option maxHeartbeats 3600000
set_option maxRecDepth 64000

def scheduled : List Nat := [13,16]

theorem scheduledNames : (pick methods scheduled).map (·.header.name) =
    ["commit_new_fee","commit_transfer_ownership"] := by decide +kernel

def proposalSet (c : Bytes) (p : Bucket.Plan) : Prop :=
  (pick methods scheduled).length = scheduled.length ∧
    ∀ d ∈ pick methods scheduled, WidthGuard.Linked c p (Fits storage)
      (Eventful.Agrees Events.all storage) d

theorem proposalEventsOf {c : Bytes} {p : Bucket.Plan} {rows : List FixedEntry.Row} {labels : List Nat}
    (ts : List WidthGuard.Trace)
    (entries : FixedEntry.Checked c p abi.methods rows)
    (destinations : jumpdests c = labels)
    (paths : FrameProof.verifyWith WidthGuard.check c p labels
      (pick methods scheduled) (pick tags scheduled) ts = true)
    (lifted : obligations (WidthGuard.Implements (Fits storage) (Eventful.Agrees Events.all storage))
      (pick methods scheduled) ts) : proposalSet c p :=
  FrameProof.certifyWith WidthGuard.check
    (P := WidthGuard.Implements (Fits storage) (Eventful.Agrees Events.all storage))
    entries destinations allTags (by decide +kernel) paths lifted
    (fun h m s id ok imp => WidthGuard.link h m s id ok imp)

end FormalEVM.ThreePool

