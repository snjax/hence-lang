def writeDeposit (p : Hence.IR.Auto.Deposit.Plan) : IO Unit := do
  let rows ← Hence.IR.Auto.Update.callRows [([],p.tail.post)]
  IO.println (p.json rows.head!).compress
