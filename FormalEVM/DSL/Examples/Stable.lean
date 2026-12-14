import FormalEVM.DSL.Contracts.Stable

namespace FormalEVM.DSL.Examples
open scoped FormalEVM.DSL.Syntax

set_option maxHeartbeats 5000000 in
link Stable nonzero outsideCancunPrecompiles { pool := 257, coinA := 30, coinB := 40, coinC := 50 }

end FormalEVM.DSL.Examples
