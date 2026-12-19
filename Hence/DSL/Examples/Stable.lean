import Hence.DSL.Contracts.Stable

namespace Hence.DSL.Examples
open scoped Hence.DSL.Syntax

set_option maxHeartbeats 5000000 in
link Stable nonzero outsideCancunPrecompiles { pool := 257, coinA := 30, coinB := 40, coinC := 50 }

end Hence.DSL.Examples
