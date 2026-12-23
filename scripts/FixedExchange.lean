namespace Hence.IR.Auto.Exchange
open Lean

private def planJson (p : Plan) : IO Json := do
  let rows ← p.cases.mapM fun c => do
    let post ← Update.callRows [([],c.tail.post)]
    pure (Json.mkObj [("pair",toJson [c.i,c.j]), ("credit",toJson c.credit),
      ("steps",toJson (c.tail.steps.map Payout.Step.json)), ("post",post.head!)])
  pure (Json.mkObj [
    ("flag",toJson p.flag), ("params",toJson (p.params.map Update.Source.json)),
    ("amount",toJson p.amount), ("reserves",toJson (p.reserves.map Update.Source.json)),
    ("cases",toJson rows)])

def exportPlan (p : Plan) : IO Unit := do
  IO.println (← planJson p).compress

def exportPlans (plans : List Plan) : IO Unit := do
  IO.println (toJson (← plans.mapM planJson)).compress

end Hence.IR.Auto.Exchange
