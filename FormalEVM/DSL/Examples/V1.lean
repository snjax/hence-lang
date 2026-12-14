import FormalEVM.DSL.Contracts.V1

namespace FormalEVM.DSL.Examples
open scoped FormalEVM.DSL.Syntax

link V1 nonzero outsideCancunPrecompiles { pool := 256, assetA := 30, assetB := 40 }

end FormalEVM.DSL.Examples
