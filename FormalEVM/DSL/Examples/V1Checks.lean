import FormalEVM.DSL.Examples.V1Total

namespace FormalEVM.DSL.Examples.V1

private def quote (name : String) (x y : Nat) (args : List Nat) (rs : List Reply)
    (static : Bool := false) : Option Result :=
  (V1.attempt name {args,sender := 300,read := seeded 301 x y,static} rs).map (·.result)

-- Exact division still costs one extra unit in the exact-output variant.
example : quote "buyB" 997 2 [1,1001] replies = some (.success 1001) := by decide +kernel
example : quote "buyB" 997 2 [1,1000] [] = some (.failure .empty) := by decide +kernel
example : quote "swapA" 997 2 [1000,1] replies = some (.success 1) := by decide +kernel
example : quote "swapB" 2 997 [1000,1] replies = some (.success 1) := by decide +kernel
example : quote "swapA" 997 2 [999,1] [] = some (.failure .empty) := by decide +kernel

example : quote "swapA" 997 2 [1000,1] [.returned 1] = none := by decide +kernel
example : quote "swapA" 997 2 [1000,1] [.returned 0] = some (.failure .empty) := by decide +kernel
example : quote "swapA" 997 2 [1000,1] [.malformed] = some (.failure .empty) := by decide +kernel
example : quote "swapA" 997 2 [1000,1] [.returned 1,.reverted] = some (.failure .empty) := by
  decide +kernel
example : quote "swapA" 997 2 [1000,1] replies true = some (.failure .staticViolation) := by
  decide +kernel

end FormalEVM.DSL.Examples.V1
