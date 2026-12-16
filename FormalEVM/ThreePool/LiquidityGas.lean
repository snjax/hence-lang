import FormalEVM.IR.Auto.Batch.MixedEstimates
import FormalEVM.ThreePool.ReadGas
import FormalEVM.ThreePool.Deposit
import FormalEVM.ThreePool.Remove
import FormalEVM.ThreePool.Imbalance

/-! Each table reuses the exact byte and semantic proofs of a liquidity
    entry. Use Calls.MoveEstimate.mixedRuns with the installed LP profile,
    covered coin keys and a successful DSL prediction. -/
namespace FormalEVM.ThreePool.LiquidityGas
open EVM IR IR.Auto IR.Auto.Batch IR.Auto.Batch.Timed FrameProof DSL.ThreePool
open ReadGas.Shares (peer)
set_option maxRecDepth 64000

def roles (live : LP.Scope) (asset : World.Address) (peers : Calls.Peers) (keys : Calls.Keys) :
    Calls.Mixed peer :=
  ⟨live,asset,peers,keys,fun _ _ _ h eq => ⟨h.1,CurveLP.Represents.same h.2 eq⟩⟩

def depositChecked := Calls.mixedEstimates
  (Calls.mixedSchedule (indices:=depositRows) peer entries rfl allTags depositPaths depositMeaning)

def removeChecked := Calls.mixedEstimates
  (Calls.mixedSchedule (indices:=removeRows) peer entries rfl allTags removePaths removeMeaning)

def imbalanceChecked := Calls.mixedEstimates
  (Calls.mixedSchedule (indices:=imbalanceRows) peer entries rfl allTags imbalancePaths imbalanceMeaning)

def singleChecked := Calls.mixedEstimates
  (Calls.mixedSchedule (indices:=singleWriteRows) peer entries rfl allTags singleWritePaths
    (singleWriteMeaning singleWriteAdmitted))

end FormalEVM.ThreePool.LiquidityGas
