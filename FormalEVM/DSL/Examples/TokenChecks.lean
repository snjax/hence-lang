import FormalEVM.DSL.Examples.TokenProof

namespace FormalEVM.DSL.Examples.Token

private def fromCall : Method := (Token.method "transferFrom").getD Token.initializer

/-- A zero debit is skipped. A bad destination still returns its typed
    error when this frame is static. -/
example : fromCall.execute {sender := 2, args := [1,0,0], static := true} [] =
    some {result := .failure (.typed "ERC20InvalidReceiver" [0])} := by decide +kernel

private def approved : State := replace (deployed 1) (.relation "limit" 1 2) 9

/-- An earlier finite allowance debit is part of the attempted updates. -/
private def reverted : Plan :=
  {result := .failure (.typed "ERC20InvalidReceiver" [0]),
   updates := [.debit (.relation "limit" 1 2) 4]}

example : fromCall.execute {sender := 2, read := approved, args := [1,0,4]} [] =
    some reverted := by decide +kernel

/-- No part of that debit can be committed. -/
example (next : State) : reverted.realizes Token approved next ↔ next = approved := by
  simp [reverted,Plan.realizes,eq_comm]

end FormalEVM.DSL.Examples.Token
