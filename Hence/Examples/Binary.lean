import Hence.DSL.Syntax

namespace Hence.Examples
open scoped Hence.DSL.Syntax

contract Add {
  external pure add(x: Nat, y: Nat) = x + y
}

contract Sub {
  external pure sub(x: Nat, y: Nat) = x - y
}

contract Mul {
  external pure mul(x: Nat, y: Nat) = x * y
}

contract Div {
  external pure div(x: Nat, y: Nat) = x / y
}

end Hence.Examples
