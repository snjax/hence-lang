namespace FormalEVM.IR.Auto.Imbalance
open Lean

def exportPlan (p : Plan) : IO Unit := do
  let post ← Update.callRows [([],p.tail.post)]
  let words (xs : List Update.Source) := toJson (xs.map Update.Source.json)
  IO.println (Json.mkObj [
    ("flag",toJson p.flag), ("read",toJson (p.querySlot,p.queryTag)),
    ("params",words p.params), ("reserves",words p.reserves), ("amounts",words p.amounts),
    ("costs",words p.costs), ("steps",toJson (p.tail.steps.map Payout.Step.json)),
    ("post",post.head!)]).compress

end FormalEVM.IR.Auto.Imbalance
