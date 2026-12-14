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
example : quote "swapA" 997 2 [1000,1] [] true = some (.failure .staticViolation) := by
  decide +kernel

-- The lock aborts before the first nonpayable child, after ordinary checks.
example : V1.attempt "swapA"
    {args := [1000,1],sender := 300,read := seeded 301 997 2,static := true} [] =
    some {result := .failure .staticViolation} := by decide +kernel
example : quote "swapA" 997 2 [999,1] [] true = some (.failure .empty) := by decide +kernel
example : quote "swapA" 997 2 [1000,1] replies true = none := by decide +kernel
example : quote "reservesA" 997 2 [] [] true = some (.success 997) := by decide +kernel

theorem locked (name : String) (c : Context) (rs : List Reply) (out : Outcome) (next : State) :
    V1.enter true name c rs out next ↔
      rs = [] ∧ out = {result := .failure .empty} ∧ next = c.read :=
  Contract.enter_locked (by rfl) name c rs out next

-- Invalid hand-built ASTs cannot skip, duplicate or defer the acquisition.
private def invoke : Rule := ⟨[],.call ⟨.addr 30,push,[.sender,.lit 10],.abi,.closed⟩⟩
private def acquire : Rule := ⟨[],.enterTransient⟩
example : guardsValid true false [invoke] = false := by decide +kernel
example : guardsValid true false [invoke,acquire] = false := by decide +kernel
example : guardsValid true false [acquire,invoke,acquire,invoke] = false := by decide +kernel
example : guardsValid true false [acquire,invoke,invoke] = true := by decide +kernel

end FormalEVM.DSL.Examples.V1
