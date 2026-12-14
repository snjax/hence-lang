import FormalEVM.IR.Auto.Remote.Sequence.Table
import FormalEVM.ThreePool.RemoteBindings

namespace FormalEVM.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool
set_option maxHeartbeats 6400000
set_option maxRecDepth 64000

def sequenceRows := [20]
theorem sequenceNames : (pick methods sequenceRows).map (·.header.name) =
    ["withdraw_admin_fees"] := by decide +kernel

def sequenceSet (c : Bytes) (p : Bucket.Plan) : Prop :=
  (pick methods sequenceRows).length = sequenceRows.length ∧ ∀ d ∈ pick methods sequenceRows,
    Remote.Sequence.Linked c p (Eventful.Ready remoteWords storage) storage d

theorem sequenceSetOf {c : Bytes} {p : Bucket.Plan} {rows : List FixedEntry.Row}
    {labels : List Nat} (ts : List Remote.Sequence.Trace)
    (entries : FixedEntry.Checked c p abi.methods rows)
    (destinations : jumpdests c = labels)
    (paths : verifyWith Remote.Sequence.check c p labels (pick methods sequenceRows) (pick tags sequenceRows) ts = true)
    (lifted : obligations (Remote.Sequence.Semantics (Eventful.Ready remoteWords storage) storage)
      (pick methods sequenceRows) ts) : sequenceSet c p :=
  Remote.Sequence.certify entries destinations allTags (by decide +kernel) paths lifted

end FormalEVM.ThreePool
