import FormalEVM.IR.Auto.InferUpdates
import FormalEVM.IR.Auto.ErrorABI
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

private def checks (rows : List Test) (errors : List DSL.Fixed.ErrorDecl) :
    IO (Array Json × List (String × Json)) := do
  let mut failures := #[]
  let mut tests := #[]
  for test in rows, i in [:rows.length] do
    if let .guard op x y name values := test then
      let some decl := errors.find? (·.name == name)
        | throw <| IO.userError s!"unknown ABI error {name}"
      failures := failures.push (toString i, Json.mkObj [
        ("selector", toJson decl.selector), ("args", toJson (values.map Source.json))])
      tests := tests.push (.arr #[.str op, x.json, y.json] : Json)
    else tests := tests.push test.json
  return (tests, failures.toList)

def callRows (plans : List (List Test × Plan)) (errors : List DSL.Fixed.ErrorDecl := []) :
    IO (List Json) := do
  unless DSL.Fixed.ErrorDecl.catalogValid errors do
    throw <| IO.userError "invalid or ambiguous ABI error catalogue"
  let rows ← plans.mapM fun (before, p) => do
    unless p.header.valid && !p.header.view do throw <| IO.userError "invalid update header"
    unless p.header.outputs.isEmpty || p.header.outputs = [.scalar .bool] do
      throw <| IO.userError "unsupported update output"
    let (tests, failures) ← checks p.tests errors
    let (entry, beforeErrors) ← checks before errors
    return Json.mkObj <| [
      ("name", toJson p.header.name),
      ("selector", toJson (EVM.methodID p.header.canonical)),
      ("types", toJson (p.header.layout.map (·.abi))),
      ("tests", toJson tests),
      ("writes", toJson (p.writes.map fun (k,v) => (k, v.json))),
      ("logs", toJson (← p.logs.mapM emission))] ++
      (if failures.isEmpty then [] else [("errors", Json.mkObj failures)]) ++
      (if p.header.outputs.isEmpty then [] else [("ack", toJson true)]) ++
      (if beforeErrors.isEmpty then [] else [("beforeErrors", Json.mkObj beforeErrors)]) ++
      (if before.isEmpty then [] else [("before", toJson entry)])
  return rows

def exportCalls (plans : List (List Test × Plan)) (errors : List DSL.Fixed.ErrorDecl := []) : IO Unit := do
  let rows ← callRows plans errors
  -- Post-call tests use a different binding space. Never drop their payloads.
  if rows.any (fun row => (row.getObjVal? "errors").isOk) then
    throw <| IO.userError "typed guards after external calls are not supported"
  IO.println (toJson rows).compress

def exportPlans (plans : List Plan) : IO Unit :=
  exportCalls (plans.map ([],·))

def exportActions (plans : List Plan) (errors : List DSL.Fixed.ErrorDecl) : IO Unit := do
  IO.println (toJson (← callRows (plans.map ([],·)) errors)).compress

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
