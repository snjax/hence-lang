import FormalEVM.IR.Auto.Batch.Infer
import FormalEVM.ThreePool.Bindings
import Lean.Data.Json

open FormalEVM IR.Auto Batch Timed Lean

private def source (b : Binding) : Json :=
  match b.src with
  | .arg k => .arr #[toJson b.key,"arg",toJson k]
  | .caller => .arr #[toJson b.key,"sender",toJson 0]
  | .lit x => .arr #[toJson b.key,"lit",toJson x]

def main : IO Unit := do
  let some p := propose DSL.ThreePool.init ThreePool.storage
    | throw (IO.userError "Cannot infer a local timed constructor from DSL")
  IO.println (Json.mkObj [
    ("types", toJson (p.types.map fun t => if t == .uint then "uint" else t.abi)),
    ("bindings", toJson (p.writes.map source)),
    ("nonzero", toJson p.nonzero), ("deadline", toJson [p.slot,p.delay])]).compress
