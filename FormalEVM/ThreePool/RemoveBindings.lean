import FormalEVM.IR.Auto.Remote.Sequence.Table
import FormalEVM.ThreePool.RemoteBindings

namespace FormalEVM.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool
set_option maxHeartbeats 6400000
set_option maxRecDepth 64000

def removeWords (s : Pool) := remoteWords s ∧ s.token < 2^160

def removeRows := [7]
theorem removeNames : (pick methods removeRows).map (·.header.name) =
    ["remove_liquidity"] := by decide +kernel

def removeSet (c : Bytes) (p : Bucket.Plan) : Prop :=
  (pick methods removeRows).length = removeRows.length ∧ ∀ d ∈ pick methods removeRows,
    Remote.Sequence.Linked c p (Eventful.Ready removeWords storage) storage d

theorem removeSetOf {c : Bytes} {p : Bucket.Plan} {rows : List FixedEntry.Row}
    {labels : List Nat} (ts : List Remote.Sequence.Trace)
    (entries : FixedEntry.Checked c p abi.methods rows)
    (destinations : jumpdests c = labels)
    (paths : verifyWith Remote.Sequence.check c p labels (pick methods removeRows) (pick tags removeRows) ts = true)
    (lifted : obligations (Remote.Sequence.Semantics (Eventful.Ready removeWords storage) storage)
      (pick methods removeRows) ts) : removeSet c p :=
  Remote.Sequence.certify entries destinations allTags (by decide +kernel) paths lifted

end FormalEVM.ThreePool
