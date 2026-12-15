namespace FormalEVM.IR.Auto.Shared
open Lean Update

private def branchJson (b : Branch) :=
  Json.arr #[b.condition.json, toJson (b.yes.map Test.json), toJson (b.no.map Test.json)]

def exportGroup (g : Group) : IO Unit := do
  unless g.view.valid && g.view.view && g.view.inputs.isEmpty do
    throw <| IO.userError "invalid shared view"
  let rows ← callRows (g.uses.map fun u => (u.before,u.post))
  IO.println (Json.mkObj [
    ("name", toJson g.view.name),
    ("selector", toJson (EVM.methodID g.view.canonical)),
    ("operands", toJson (g.operands.map Source.json)),
    ("uses", toJson (rows.zip (g.uses.map fun u => u.branch.map branchJson)))]).compress

end FormalEVM.IR.Auto.Shared
