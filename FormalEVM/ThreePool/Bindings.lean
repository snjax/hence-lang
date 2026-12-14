import FormalEVM.IR.Auto.NamedStorage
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

-- Row order is physical slot order. A source view may select a subset
-- of these names in any order.
named_storage slotNames, storage (a : Pool) := [
  "coinX" => a.coins.x, "coinY" => a.coins.y, "coinZ" => a.coins.z,
  "rawX" => a.balances.x, "rawY" => a.balances.y, "rawZ" => a.balances.z,
  "fee" => a.fee, "admin_fee" => a.adminFee,
  "owner" => a.owner, "token" => a.token,
  "initial_A" => a.initialA, "future_A" => a.futureA,
  "initialTime" => a.initialTime, "futureTime" => a.futureTime,
  "admin_actions_deadline" => a.feeDeadline,
  "transfer_ownership_deadline" => a.ownerDeadline,
  "future_fee" => a.futureFee, "future_admin_fee" => a.futureAdminFee,
  "future_owner" => a.futureOwner,
  "killed" => if a.killed then 1 else 0, "killDeadline" => a.killDeadline]

def slot (name : String) := slotNames.idxOf name

open Surface in
/-- Public storage projection. Private slots and future extensions stay arbitrary. -/
def fields : List (FieldRead Pool) := [
  array "coins" (slot "coinX") 3 .address (·.coins.get),
  array "balances" (slot "rawX") 3 .uint (·.balances.get),
  scalar "fee" (slot "fee") .uint (·.fee),
  scalar "admin_fee" (slot "admin_fee") .uint (·.adminFee),
  scalar "owner" (slot "owner") .address (·.owner),
  scalar "initial_A" (slot "initial_A") .uint (·.initialA),
  scalar "future_A" (slot "future_A") .uint (·.futureA),
  scalar "initial_A_time" (slot "initialTime") .uint (·.initialTime),
  scalar "future_A_time" (slot "futureTime") .uint (·.futureTime),
  scalar "admin_actions_deadline" (slot "admin_actions_deadline") .uint (·.feeDeadline),
  scalar "transfer_ownership_deadline" (slot "transfer_ownership_deadline") .uint (·.ownerDeadline),
  scalar "future_fee" (slot "future_fee") .uint (·.futureFee),
  scalar "future_admin_fee" (slot "future_admin_fee") .uint (·.futureAdminFee),
  scalar "future_owner" (slot "future_owner") .address (·.futureOwner)]

theorem slotCount (a : Pool) : (storage a).length = slotNames.length := rfl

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

theorem allTags : methods.map (fun d => FixedEntry.tag d.header) = tags :=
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
