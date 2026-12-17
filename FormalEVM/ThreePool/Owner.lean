import FormalEVM.ThreePool.GetterGas
import FormalEVM.IR.Auto.Batch.ExtractGetter

namespace FormalEVM.ThreePool.Owner
open IR.Auto DSL.ThreePool Batch.Timed.Calls
set_option maxRecDepth 64000
set_option maxHeartbeats 1500000

def endpoint := Surface.scalarQuery "owner" .address Pool.owner
def estimate : GetterEstimate := ⟨"owner()",2128,2324⟩

theorem valid : GetterEstimate.Valid code fields endpoint estimate := by
  verify_getter GetterGas.checked at 4

theorem tariff : GetterEstimate.Scalar code fields 0x8da5cb5b 2324 Pool.owner :=
  valid.scalar 4 (by exact ⟨_,rfl⟩) (by decide +kernel)

end FormalEVM.ThreePool.Owner
