import Hence.IR.Auto.Batch.QueryGas
import Hence.ThreePool.Kernels
import Hence.ThreePool.Prices

namespace Hence.ThreePool.QueryGas
open EVM IR IR.Auto Batch.Timed DSL.ThreePool
set_option maxRecDepth 64000

def ampChecked := Calls.queryEstimates (indices:=quoteA) entries rfl allTags ampPaths ampMeaning

def quotesChecked :=
  Calls.queryEstimates (indices:=quoteRows) entries rfl allTags quotePaths quoteMeaning

end Hence.ThreePool.QueryGas
