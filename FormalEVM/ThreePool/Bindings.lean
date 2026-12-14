import FormalEVM.IR.Auto.ActionTable
import FormalEVM.Examples.ThreePoolRouter
import FormalEVM.DSL.ThreePool.Contract

/-! The public storage projection and administrative writes are independent
    of code placement. An arbitrary linker supplies trace hints and proves
    the jump destinations and ABI table for its final image. -/
namespace FormalEVM.ThreePool
open EVM IR IR.Auto DSL.ThreePool
set_option maxHeartbeats 3600000
set_option maxRecDepth 64000

open Surface in
/-- Public storage projection. Private slots and future extensions stay arbitrary. -/
def fields : List (FieldRead Pool) := [
  array "coins" 0 3 .address (·.coins.get),
  array "balances" 3 3 .uint (·.balances.get),
  scalar "fee" 6 .uint (·.fee),
  scalar "admin_fee" 7 .uint (·.adminFee),
  scalar "owner" 8 .address (·.owner),
  scalar "initial_A" 10 .uint (·.initialA),
  scalar "future_A" 11 .uint (·.futureA),
  scalar "initial_A_time" 12 .uint (·.initialTime),
  scalar "future_A_time" 13 .uint (·.futureTime),
  scalar "admin_actions_deadline" 14 .uint (·.feeDeadline),
  scalar "transfer_ownership_deadline" 15 .uint (·.ownerDeadline),
  scalar "future_fee" 16 .uint (·.futureFee),
  scalar "future_admin_fee" 17 .uint (·.futureAdminFee),
  scalar "future_owner" 18 .address (·.futureOwner)]

def storage (a : Pool) : List Nat :=
  [a.coins.x,a.coins.y,a.coins.z,a.balances.x,a.balances.y,a.balances.z,
   a.fee,a.adminFee,a.owner,a.token,a.initialA,a.futureA,a.initialTime,a.futureTime,
   a.feeDeadline,a.ownerDeadline,a.futureFee,a.futureAdminFee,a.futureOwner,
   if a.killed then 1 else 0,a.killDeadline]

def admin : List Nat := [15,18,22,23]

open FrameProof in
theorem names : (pick methods admin).map (·.header.name) =
    ["revert_new_parameters","revert_transfer_ownership","kill_me","unkill_me"] := by
  decide +kernel

def readSet (c : Bytes) (p : Bucket.Plan) : Prop := Surface.Views c p fields (methods.drop 24)

open FrameProof in
def writeSet (c : Bytes) (p : Bucket.Plan) : Prop :=
  (pick methods admin).length = admin.length ∧ ∀ d ∈ pick methods admin, Linked c p storage d

def tags := Examples.ThreePoolRouter.plan.methods.map Bucket.Method.tag

private theorem allTags : methods.map (fun d => FixedEntry.tag d.header) = tags :=
  Surface.bindMaps (get := DSL.Fixed.Endpoint.header)
    (key := DSL.Fixed.Header.canonical) (xs := methods) Examples.ThreePoolRouter.wired (by decide +kernel)

variable {c : Bytes} {p : Bucket.Plan} {rows : List FixedEntry.Row} {labels : List Nat}

theorem publicReadsOf (ts : List WP.Trace)
    (entries : FixedEntry.Checked c p abi.methods rows)
    (destinations : jumpdests c = labels)
    (paths : Surface.check c p labels fields (tags.drop 24) ts = true)
    (lifted : Surface.semantics fields ts) : readSet c p :=
  Surface.link (ds:=methods) entries destinations paths lifted allTags rfl

open FrameProof in
theorem localWritesOf (ts : List FrameProof.Flow)
    (entries : FixedEntry.Checked c p abi.methods rows)
    (destinations : jumpdests c = labels)
    (paths : FrameProof.verify c p labels (pick methods admin) (pick tags admin) ts = true)
    (lifted : obligations (Implements storage) (pick methods admin) ts) : writeSet c p :=
  FrameProof.certify (P := Implements storage) entries destinations allTags (by decide +kernel)
    paths lifted (fun h m s id ok imp => FrameProof.link h m s id ok imp)

end FormalEVM.ThreePool
