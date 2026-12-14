import FormalEVM.DSL.Syntax

namespace FormalEVM.DSL.Examples
open scoped FormalEVM.DSL.Syntax

contract Arithmetic {
  external pure add(x: Nat, y: Nat) = x + y
  external pure sub(x: Nat, y: Nat) = x - y
}

end FormalEVM.DSL.Examples
