import FormalEVM.IR.Auto.Batch.LeafRead
import FormalEVM.CurveLP.External
import FormalEVM.ThreePool.Estimate
import FormalEVM.ThreePool.SingleExit
import FormalEVM.ThreePool.Roles
import FormalEVM.ThreePool.RemoteHints

/-! Funding certificates for the two read-only peer interfaces used by
ThreePool. Both tables depend on the actual client, the installed peer
image and lifted paths. There are no expected fees in this module.
A missing estimate gives no liveness guarantee. A present estimate still
requires the initial-state and DSL prediction hypotheses of the runs rules. -/
namespace FormalEVM.ThreePool.ReadGas
open EVM IR IR.Auto IR.Auto.Batch IR.Auto.Batch.Timed FrameProof
open DSL.ThreePool DSL.ThreePool.Math
set_option maxHeartbeats 8000000
set_option maxRecDepth 64000

namespace Coins

def traces : List Remote.Hint := [(true,surplusBody),(false,donationBody)]

theorem effects : TokenPeer.Effects coinMethods Token.code :=
  TokenPeer.effects (by decide +kernel)

theorem funded : Calls.readRows code plan (Eventful.Ready remoteWords storage) storage
    (pick methods remoteRows) traces := by
  unfold traces
  apply Calls.readSchedule (indices := remoteRows) entries destinations allTags
  · verify_remote_paths
  replay_remote [surplusBody,donationBody,storage,remoteWords,Triple.Fits,
    Triple.get,Pool.surplus,Pool.funds,Assets.read,Assets.balanceOf,each,commit]

def table (client peer : Bytes) (ts := traces) :=
  Calls.readEstimates client plan methods remoteRows ts peer coinMethods

/-- Each price is paired with the DSL replay needed by ReadEstimate.runs. -/
def checked : Option {bs : List Calls.ReadEstimate // obligations (fun d b => ∃ t : Remote.Hint,
    Calls.ReadFunded code plan (Eventful.Ready remoteWords storage) storage d t.2 ∧
    Calls.priceRead plan coinMethods d.header t = some b) (pick methods remoteRows) bs} :=
  match eq : table code Token.code with
  | none => none
  | some bs => some ⟨bs,Calls.readEstimates_funded funded eq⟩

end Coins

namespace Shares

def peer : Calls.ReadPeer LP.Scope :=
  ⟨CurveLP.External.profile,lpMethods,CurveLP.External.effects (by decide +kernel),rfl⟩

def traces : List Remote.Hint := [(true,virtualBody)]

def table (client image : Bytes) :=
  peer.table client plan methods virtualRows traces image

theorem funded : Calls.pricedRows code plan (Eventful.Ready virtualWords storage)
    storage (pick methods virtualRows) traces :=
  Calls.pricedSchedule (indices := virtualRows) entries rfl allTags virtualPaths virtualMeaning

def checked := peer.checked methods virtualRows funded

def estimateChecked := peer.checked methods estimateRows
  (Calls.pricedSchedule (indices := estimateRows) entries rfl allTags estimatePaths estimateMeaning)

def oneChecked := peer.checked methods singleRows
  (Calls.pricedSchedule (indices := singleRows) entries rfl allTags singlePaths
    (singleMeaningOfMachine singleAdmitted))

end Shares
end FormalEVM.ThreePool.ReadGas
