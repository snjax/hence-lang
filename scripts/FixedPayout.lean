namespace FormalEVM.IR.Auto.Payout
open Lean

def exportPlan (p : Plan) : IO Unit := do
  let post ← Update.callRows [([],p.post)]
  IO.println (toJson (p.steps.map Step.json,post.head!)).compress

end FormalEVM.IR.Auto.Payout
