import FormalEVM.DSL

namespace FormalEVM.DSL.Examples
open scoped FormalEVM.DSL.Syntax

contract Roots {
  external pure ceilRoot(n: Nat) = boundary x <= n { x*x >= n }

  transition root(a: Nat) {
    return boundary x <= a { x*x >= a }
  }

  external nested(n: Nat, upper: Nat) {
    let first = root(n)
    let second = boundary v <= upper { v*2 >= first }
    return second
  }
}

private def run (name : String) (args : List Nat) : Option Result :=
  ((Roots.method name).bind (·.execute {args})).map (·.result)

example : run "ceilRoot" [0] = some (.success 0) := by decide +kernel
example : run "ceilRoot" [9] = some (.success 3) := by decide +kernel
example : run "ceilRoot" [10] = some (.success 4) := by decide +kernel
example : run "nested" [81,10] = some (.success 5) := by decide +kernel
example : run "nested" [81,4] = some (.failure .empty) := by decide +kernel
example : run "nested" [2,1] = some (.success 1) := by decide +kernel
example : run "ceilRoot" [10^48] = some (.success (10^24)) := by decide +kernel

end FormalEVM.DSL.Examples
