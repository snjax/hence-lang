import Hence.DSL.Syntax

namespace Hence.DSL.Examples
open scoped Hence.DSL.Syntax

contract Arithmetic {
  external pure add(x: Nat, y: Nat) = x + y
  external pure sub(x: Nat, y: Nat) = x - y
}

end Hence.DSL.Examples
