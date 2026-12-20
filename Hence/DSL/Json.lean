import Hence.DSL.Core
import Lean.Data.Json

namespace Hence.DSL
open Lean

private def namedArg (ty : String) (indexed : Option Bool := none) : Json :=
  Json.mkObj ([("type", toJson ty),("name", toJson "")] ++
    (indexed.toList.map fun i => ("indexed", toJson i)))

private def arg (ty : Ty) (indexed : Option Bool := none) : Json := namedArg ty.abi indexed

private def inputs : List Ty → List Json
  | [] => []
  | .uintHi :: .uintLo :: rest =>
    Json.mkObj [("type","tuple"), ("name",""),
      ("components", toJson [namedArg "uint256",namedArg "uint256"])] :: inputs rest
  | t :: rest => arg t :: inputs rest

private def mutability : Mutability → String
  | .view => "view"
  | .pure => "pure"
  | .nonpayable => "nonpayable"

def abiJsonWith (spec : Interface) (output : Signature → String) : Json :=
  let functions := spec.functions.map fun f =>
    Json.mkObj [("type","function"), ("name", toJson f.name),
      ("stateMutability", toJson (mutability f.mutability)),
      ("inputs", toJson (inputs f.inputs)),
      ("outputs", toJson (if f.output == .unit then [] else [namedArg (output f)]))]
  let events := spec.events.map fun e =>
    Json.mkObj [("type","event"), ("name",toJson e.name), ("anonymous",toJson false),
      ("inputs",toJson (e.inputs.zipWith (fun t i => arg t (some i)) e.indexed))]
  let errors := spec.errors.map fun e =>
    Json.mkObj [("type","error"), ("name",toJson e.name),
      ("inputs",toJson (e.inputs.map fun t => arg t))]
  toJson (functions ++ events ++ errors)

def abiJson (spec : Interface) : Json := abiJsonWith spec (·.output.abi)

end Hence.DSL
