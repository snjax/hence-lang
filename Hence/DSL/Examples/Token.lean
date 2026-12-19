import Hence.DSL.FixedToken

namespace Hence.DSL.Examples
open scoped Hence.DSL.Syntax Hence.DSL.FixedToken

contract Token is FixedToken {
  name = "Formal Token"
  symbol = "FMT"
  decimals = 18
  supply = 10^24
}

end Hence.DSL.Examples
