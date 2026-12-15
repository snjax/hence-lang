def writeDeposit (p : FormalEVM.IR.Auto.Deposit.Plan) : IO Unit := do
  let rows ← FormalEVM.IR.Auto.Update.callRows [([],p.tail.post)]
  IO.println (p.json rows.head!).compress
