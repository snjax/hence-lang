import FormalEVM.IR.Auto.InferUpdates
import FormalEVM.EVM.Keccak
import Lean.Data.Json

namespace FormalEVM.IR.Auto.Update
open Lean

private def emission (log : Emission) : IO Json := do
  let index := log.event.inputs.flatMap fun (f, idx) => List.replicate f.layout.length idx
  unless log.event.valid && index.length == log.values.length do
    throw <| IO.userError s!"invalid log for event {log.event.name}"
  return Json.mkObj [
    ("name", toJson log.event.name),
    ("tag", toJson (EVM.keccak log.event.canonical.toUTF8.toList)),
    ("args", toJson (index.zip (log.values.map Source.json)))]

def callRows (plans : List (List Test × Plan)) : IO (List Json) := do
  let rows ← plans.mapM fun (before, p) => do
    unless p.header.valid && !p.header.view do throw <| IO.userError "invalid update header"
    unless p.header.outputs.isEmpty || p.header.outputs = [.scalar .bool] do
      throw <| IO.userError "unsupported update output"
    return Json.mkObj <| [
      ("name", toJson p.header.name),
      ("selector", toJson (EVM.methodID p.header.canonical)),
      ("types", toJson (p.header.layout.map (·.abi))),
      ("tests", toJson (p.tests.map Test.json)),
      ("writes", toJson (p.writes.map fun (k,v) => (k, v.json))),
      ("logs", toJson (← p.logs.mapM emission))] ++
      (if p.header.outputs.isEmpty then [] else [("ack", toJson true)]) ++
      (if before.isEmpty then [] else [("before", toJson (before.map Test.json))])
  return rows

def exportCalls (plans : List (List Test × Plan)) : IO Unit := do
  IO.println (toJson (← callRows plans)).compress

def exportPlans (plans : List Plan) : IO Unit :=
  exportCalls (plans.map ([],·))

-- Keep the replay partition in one place for both Lean and the lifter.
def exportLocalRows (data : LocalRows) : IO Unit := do
  let rows ← callRows (data.plans.map ([],·))
  let annotated := (rows.zip data.plans).map fun (row,p) =>
    row.setObjVal! "replay" <| .str <| match p.replay with
      | .write => "write"
      | .event => "event"
      | .guarded => "guarded"
  IO.println (toJson annotated).compress

end FormalEVM.IR.Auto.Update
