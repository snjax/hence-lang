import FormalEVM.DSL.Contracts.Liquidity

namespace FormalEVM.DSL.Examples
open scoped FormalEVM.DSL.Syntax

link Liquidity nonzero outsideCancunPrecompiles { pool := 256, assetA := 30, assetB := 40 }

end FormalEVM.DSL.Examples
