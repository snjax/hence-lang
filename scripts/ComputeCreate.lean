import FormalEVM.EVM.CreateAddress

open FormalEVM.EVM

def main (args : List String) : IO Unit := do
  let (account, start, count) ← match args with
    | [a, n] => pure (a, n, 3)
    | [a, n, "2"] => pure (a, n, 2)
    | [a, n, "4"] => pure (a, n, 4)
    | _ => throw (IO.userError "Expected sender and first nonce, optionally followed by 2 or 4")
  let some sender := account.toNat? | throw (IO.userError "Expected a decimal sender")
  let some n := start.toNat? | throw (IO.userError "Expected a decimal nonce")
  if h : sender < 2^160 then
    unless n + count ≤ 2^64 - 1 do throw (IO.userError "Too few nonces for requested creations")
    for i in [:count] do
      IO.println (Create.address ⟨sender,h⟩ (n+i)).val
  else throw (IO.userError "Sender exceeds 160 bits")
