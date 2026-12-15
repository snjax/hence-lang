import FormalEVM.IR.Auto.Batch.Local
import FormalEVM.ThreePool.Storage
import FormalEVM.IR.Auto.ActionTable
import FormalEVM.ThreePool.Selectors

/-! The public storage projection and administrative writes are independent
    of code placement. An arbitrary linker supplies trace hints and proves
    the jump destinations and ABI table for its final image. -/
namespace FormalEVM.ThreePool
open EVM IR IR.Auto DSL.ThreePool
set_option maxHeartbeats 3600000
set_option maxRecDepth 64000

def readSet (c : Bytes) (p : Bucket.Plan) : Prop := Surface.Views c p fields (FrameProof.pick methods readRows)

open FrameProof in
def writeSet (c : Bytes) (p : Bucket.Plan) : Prop :=
  (pick methods admin).length = admin.length ∧ ∀ d ∈ pick methods admin, Linked c p storage d

variable {c : Bytes} {p : Bucket.Plan} {rows : List FixedEntry.Row} {labels : List Nat}

theorem publicReadsOf (ts : List WP.Trace)
    (entries : FixedEntry.Checked c p abi.methods rows)
    (destinations : jumpdests c = labels)
    (paths : Surface.check c p labels fields (FrameProof.pick tags readRows) ts = true)
    (lifted : Surface.semantics fields ts) : readSet c p :=
  Batch.Local.readSet (ds:=methods) entries destinations paths lifted allTags rfl

open FrameProof in
theorem localWritesOf (ts : List FrameProof.Flow)
    (entries : FixedEntry.Checked c p abi.methods rows)
    (destinations : jumpdests c = labels)
    (paths : FrameProof.verify c p labels (pick methods admin) (pick tags admin) ts = true)
    (lifted : obligations (Implements storage) (pick methods admin) ts) : writeSet c p :=
  FrameProof.certify (P := Implements storage) entries destinations allTags (by decide +kernel)
    paths lifted (fun h m s id ok imp => FrameProof.link h m s id ok imp)

end FormalEVM.ThreePool
