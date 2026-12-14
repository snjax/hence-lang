import FormalEVM.DSL.Syntax
import FormalEVM.IR.Formula

namespace FormalEVM.Tests.Formula
open scoped FormalEVM.DSL.Syntax

contract SumOverThree {
  external pure quote(x: Nat, y: Nat) = (x + y) / 3
}

contract OversizeProduct {
  external pure quote(x: Nat, y: Nat) = (x * y) / x
}

contract ViewOnly {
  external view quote(x: Nat, y: Nat) = x + y
}

contract NeedsStorage {
  state supply: Nat
  external pure quote(x: Nat, y: Nat) = x + y
}

example : (IR.Formula.propose SumOverThree).isSome := by decide +kernel
/-- Reverting at x*y overflows would reject a representable answer. -/
example : (IR.Formula.propose OversizeProduct).isNone := by decide +kernel
example : (IR.Formula.propose ViewOnly).isNone := by decide +kernel
example : (IR.Formula.propose NeedsStorage).isNone := by decide +kernel

end FormalEVM.Tests.Formula
