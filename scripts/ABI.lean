import FormalEVM.DSL.Examples.QuotaReport
import FormalEVM.Examples.Binary
import FormalEVM.DSL.Examples.Flash
import FormalEVM.DSL.Examples.Token
import FormalEVM.DSL.Examples.V1
import FormalEVM.DSL.Examples.Stable
import FormalEVM.DSL.Examples.Quota
import Lean.Data.Json

open FormalEVM.DSL Lean

private def arg (ty : Ty) (indexed : Option Bool := none) : Json :=
  Json.mkObj ([("type", toJson ty.abi),("name", toJson "")] ++
    (indexed.toList.map fun i => ("indexed", toJson i)))

private def mutability : Mutability → String
  | .view => "view"
  | .pure => "pure"
  | .nonpayable => "nonpayable"

private def abi (spec : Interface) : Json :=
  let functions := spec.functions.map fun f =>
    Json.mkObj [("type","function"), ("name", toJson f.name),
      ("stateMutability", toJson (mutability f.mutability)),
      ("inputs", toJson (f.inputs.map fun t => arg t)),
      ("outputs", toJson (if f.output == .unit then [] else [arg f.output]))]
  let events := spec.events.map fun e =>
    Json.mkObj [("type","event"), ("name",toJson e.name), ("anonymous",toJson false),
      ("inputs",toJson (e.inputs.zipWith (fun t i => arg t (some i)) e.indexed))]
  let errors := spec.errors.map fun e =>
    Json.mkObj [("type","error"), ("name",toJson e.name),
      ("inputs",toJson (e.inputs.map fun t => arg t))]
  toJson (functions ++ events ++ errors)

def main : IO Unit := do
  let contracts := [Examples.Token,Examples.V1,Examples.Stable,Examples.Quota,Examples.QuotaReport,Examples.QuotaRebase,Examples.Flash,
    FormalEVM.Examples.Add,FormalEVM.Examples.Sub,FormalEVM.Examples.Mul,FormalEVM.Examples.Div]
  IO.println (Json.mkObj (contracts.map fun c => (c.name, abi c.abi))).compress
