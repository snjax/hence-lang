import FormalEVM.IR.Auto.InferUpdates
import FormalEVM.EVM.Keccak
import Lean.Data.Json

namespace FormalEVM.IR.Auto.Update
open Lean

private def src : Source → Json
  | .temp i => toJson ("temp", i)
  | .arg i => toJson ("arg", i)
  | .slot k => toJson ("slot", k)
  | .lit n => toJson ("lit", n)
  | .caller => toJson ("caller", 0)
  | .time => toJson ("time", 0)

private def test : Test → Json
  | .add x y => .arr #[.str "add", src x, src y]
  | .sub x y => .arr #[.str "sub", src x, src y]
  | .subFinite x y => .arr #[.str "subFinite", src x, src y]
  | .mul x y => .arr #[.str "mul", src x, src y]
  | .div x y => .arr #[.str "div", src x, src y]
  | .eq x y => .arr #[.str "eq", src x, src y]
  | .lt x y => .arr #[.str "lt", src x, src y]
  | .le x y => .arr #[.str "le", src x, src y]

private def emission (log : Emission) : IO Json := do
  let index := log.event.inputs.flatMap fun (f, idx) => List.replicate f.layout.length idx
  unless log.event.valid && index.length == log.values.length do
    throw <| IO.userError s!"invalid log for event {log.event.name}"
  return Json.mkObj [
    ("name", toJson log.event.name),
    ("tag", toJson (EVM.keccak log.event.canonical.toUTF8.toList)),
    ("args", toJson (index.zip (log.values.map src)))]

def exportCalls (plans : List (List Test × Plan)) : IO Unit := do
  let rows ← plans.mapM fun (before, p) => do
    unless p.header.valid && !p.header.view do throw <| IO.userError "invalid update header"
    unless p.header.outputs.isEmpty || p.header.outputs = [.scalar .bool] do
      throw <| IO.userError "unsupported update output"
    return Json.mkObj <| [
      ("name", toJson p.header.name),
      ("selector", toJson (EVM.methodID p.header.canonical)),
      ("types", toJson (p.header.layout.map (·.abi))),
      ("tests", toJson (p.tests.map test)),
      ("writes", toJson (p.writes.map fun (k,v) => (k, src v))),
      ("logs", toJson (← p.logs.mapM emission))] ++
      (if p.header.outputs.isEmpty then [] else [("ack", toJson true)]) ++
      (if before.isEmpty then [] else [("before", toJson (before.map test))])
  IO.println (toJson rows).compress

def exportPlans (plans : List Plan) : IO Unit :=
  exportCalls (plans.map ([],·))

end FormalEVM.IR.Auto.Update
