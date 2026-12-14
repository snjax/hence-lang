import FormalEVM.DSL.Core
import Lean.Data.Json

namespace FormalEVM.DSL
open Lean

private def arg (ty : Ty) (indexed : Option Bool := none) : Json :=
  Json.mkObj ([("type", toJson ty.abi),("name", toJson "")] ++
    (indexed.toList.map fun i => ("indexed", toJson i)))

private def mutability : Mutability → String
  | .view => "view"
  | .pure => "pure"
  | .nonpayable => "nonpayable"

def abiJson (spec : Interface) : Json :=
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

end FormalEVM.DSL
