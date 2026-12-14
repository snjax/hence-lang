import FormalEVM.IR.Auto.Remote.Replay
import FormalEVM.ThreePool.Bindings

namespace FormalEVM.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool
set_option maxHeartbeats 6400000
set_option maxRecDepth 64000

def remoteWords (s : Pool) :=
  s.coins.x < 2^160 ∧ s.coins.y < 2^160 ∧ s.coins.z < 2^160 ∧ s.balances.Fits

def remoteRows := [19,21]
theorem remoteNames : (pick methods remoteRows).map (·.header.name) =
    ["admin_balances","donate_admin_fees"] := by decide +kernel

def remoteSet (c : Bytes) (p : Bucket.Plan) : Prop :=
  (pick methods remoteRows).length = remoteRows.length ∧ ∀ d ∈ pick methods remoteRows,
    Remote.Linked c p (Eventful.Ready remoteWords storage) storage d

theorem remoteSetOf {c : Bytes} {p : Bucket.Plan} {rows : List FixedEntry.Row}
    {labels : List Nat} (ts : List Remote.Hint)
    (entries : FixedEntry.Checked c p abi.methods rows)
    (destinations : jumpdests c = labels)
    (paths : verifyWith Remote.validate c p labels (pick methods remoteRows) (pick tags remoteRows) ts = true)
    (lifted : obligations (Remote.Semantics (Eventful.Ready remoteWords storage) storage)
      (pick methods remoteRows) ts) : remoteSet c p :=
  Remote.certify entries destinations allTags (by decide +kernel) paths lifted

end FormalEVM.ThreePool
