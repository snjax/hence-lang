namespace Hence.IR.Auto.Payout
open Lean

def exportPlan (p : Plan) : IO Unit := do
  let post ← Update.callRows [([],p.post)]
  IO.println (toJson (p.steps.map Step.json,post.head!)).compress

end Hence.IR.Auto.Payout
