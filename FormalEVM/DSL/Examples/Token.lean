import FormalEVM.DSL.FixedToken

namespace FormalEVM.DSL.Examples
open scoped FormalEVM.DSL.Syntax FormalEVM.DSL.FixedToken

contract Token is FixedToken {
  name = "Formal Token"
  symbol = "FMT"
  decimals = 18
  supply = 10^24
}

end FormalEVM.DSL.Examples
