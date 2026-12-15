namespace FormalEVM.IR.Auto.Exchange
open Lean

def exportPlan (p : Plan) : IO Unit := do
  let rows ← p.cases.mapM fun c => do
    let post ← Update.callRows [([],c.tail.post)]
    pure (Json.mkObj [("pair",toJson [c.i,c.j]), ("credit",toJson c.credit),
      ("steps",toJson (c.tail.steps.map Payout.Step.json)), ("post",post.head!)])
  IO.println (Json.mkObj [
    ("flag",toJson p.flag), ("params",toJson (p.params.map Update.Source.json)),
    ("amount",toJson p.amount), ("reserves",toJson (p.reserves.map Update.Source.json)),
    ("cases",toJson rows)]).compress

end FormalEVM.IR.Auto.Exchange
