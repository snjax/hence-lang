import FormalEVM.IR.Auto.EventReplay
import FormalEVM.ThreePool.Bindings

namespace FormalEVM.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool
set_option maxHeartbeats 3600000
set_option maxRecDepth 64000

/-- Exactly the queued words that the actions may expose in their ABI logs. -/
def queued (a : Pool) := a.futureFee < 2^256 ∧ a.futureAdminFee < 2^256 ∧ a.futureOwner < 2^160

def applying : List Nat := [14,17]

theorem applyingNames : (pick methods applying).map (·.header.name) =
    ["apply_new_fee","apply_transfer_ownership"] := by decide +kernel

def eventSet (c : Bytes) (p : Bucket.Plan) : Prop :=
  (pick methods applying).length = applying.length ∧
    ∀ d ∈ pick methods applying, Eventful.Linked Events.all queued c p storage d

theorem applyEventsOf {c : Bytes} {p : Bucket.Plan} {rows : List FixedEntry.Row} {labels : List Nat}
    (ts : List FrameProof.Flow)
    (entries : FixedEntry.Checked c p abi.methods rows)
    (destinations : jumpdests c = labels)
    (paths : FrameProof.verify c p labels (pick methods applying) (pick tags applying) ts = true)
    (lifted : obligations (Eventful.Implements Events.all queued storage) (pick methods applying) ts) :
    eventSet c p :=
  FrameProof.certify (P := Eventful.Implements Events.all queued storage) entries destinations
    allTags (by decide +kernel) paths lifted (fun h m s id ok imp => Eventful.link h m s id ok imp)

end FormalEVM.ThreePool
