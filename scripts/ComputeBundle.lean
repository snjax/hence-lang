import FormalEVM.EVM.CreateAddress

/- Address suggestions only. The generated plan independently proves
   placement from the sender and nonce with decide +kernel. -/
def main (argv : List String) : IO Unit := do
  let [some sender, some first, some count] := argv.map String.toNat?
    | throw (IO.userError "Expected decimal sender, starting nonce and deployment count")
  if bound : sender < 2^160 then
    unless first + count ≤ 2^64 - 1 do throw (IO.userError "Insufficient nonces")
    for i in [:count] do
      IO.println (FormalEVM.EVM.Create.address ⟨sender,bound⟩ (first+i)).val
  else throw (IO.userError "Sender exceeds 160 bits")
