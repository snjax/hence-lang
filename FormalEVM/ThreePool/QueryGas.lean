import FormalEVM.IR.Auto.Batch.QueryGas
import FormalEVM.ThreePool.Kernels
import FormalEVM.ThreePool.Prices

namespace FormalEVM.ThreePool.QueryGas
open EVM IR IR.Auto Batch.Timed DSL.ThreePool
set_option maxRecDepth 64000

def ampChecked := Calls.queryEstimates (indices:=quoteA) entries rfl allTags ampPaths ampMeaning

def quotesChecked :=
  Calls.queryEstimates (indices:=quoteRows) entries rfl allTags quotePaths quoteMeaning

end FormalEVM.ThreePool.QueryGas
