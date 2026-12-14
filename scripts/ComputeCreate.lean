import FormalEVM.EVM.CreateAddress

open FormalEVM.EVM

def main (args : List String) : IO Unit := do
  let [account, start] := args | throw (IO.userError "Expected sender and first nonce")
  let some sender := account.toNat? | throw (IO.userError "Expected a decimal sender")
  let some n := start.toNat? | throw (IO.userError "Expected a decimal nonce")
  if h : sender < 2^160 then
    unless n + 3 ≤ 2^64 - 1 do throw (IO.userError "Too few nonces for three creations")
    for i in [0,1,2] do
      IO.println (Create.address ⟨sender,h⟩ (n+i)).val
  else throw (IO.userError "Sender exceeds 160 bits")
