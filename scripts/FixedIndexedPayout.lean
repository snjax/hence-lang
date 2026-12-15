namespace FormalEVM.IR.Auto.IndexedPayout
open Lean

def exportPlan (p : Plan) : IO Unit := do
  let rows ← p.tails.mapM fun c => do
    let post ← Update.callRows [([],c.post)]
    pure (toJson (c.steps.map Payout.Step.json,post.head!))
  IO.println (Json.mkObj [("shared",toJson p.shared),("tails",toJson rows)]).compress

end FormalEVM.IR.Auto.IndexedPayout
