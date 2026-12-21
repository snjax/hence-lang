import Hence.EVM.CreateAddress

open Hence.EVM

def main (args : List String) : IO Unit := do
  let (account, start, count) ← match args with
    | [a, n] => pure (a, n, 3)
    | [a, n, k] => do
      let some count := k.toNat? | throw (IO.userError "Expected a decimal count")
      if count = 0 then throw (IO.userError "Expected a positive count")
      pure (a, n, count)
    | _ => throw (IO.userError "Expected sender and first nonce, optionally followed by a count")
  let some sender := account.toNat? | throw (IO.userError "Expected a decimal sender")
  let some n := start.toNat? | throw (IO.userError "Expected a decimal nonce")
  if h : sender < 2^160 then
    unless n + count ≤ 2^64 - 1 do throw (IO.userError "Too few nonces for requested creations")
    for i in [:count] do
      IO.println (Create.address ⟨sender,h⟩ (n+i)).val
  else throw (IO.userError "Sender exceeds 160 bits")
