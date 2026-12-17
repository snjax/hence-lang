import FormalEVM.DSL.Fixed.Protocol
import Lean.Data.Json

namespace FormalEVM.DSL.Fixed
open Lean

private def param (t : Field) (idx : Option Bool := none) :=
  Json.mkObj ([("name",toJson ""),("type",toJson t.abi)] ++
    idx.toList.map fun i => ("indexed",toJson i))

def Header.json (h : Header) : Json :=
  Json.mkObj [("type","function"),("name",toJson h.name),
      ("stateMutability",if h.view then "view" else "nonpayable"),
      ("inputs",toJson (h.inputs.map fun t => param t)),
      ("outputs",toJson (h.outputs.map fun t => param t))]

def ErrorDecl.json (e : ErrorDecl) : Json :=
  Json.mkObj [("type","error"),("name",toJson e.name),
    ("inputs",toJson (e.inputs.map fun t => param t))]

def Interface.jsonWithErrors (a : Interface) (errors : List ErrorDecl) : Json :=
  let ctor := Json.mkObj [("type","constructor"),("stateMutability","nonpayable"),
    ("inputs",toJson (a.constructor.map fun t => param t))]
  let methods := a.methods.map Header.json
  let events := a.events.map fun e =>
    Json.mkObj [("type","event"),("name",toJson e.name),("anonymous",toJson false),
      ("inputs",toJson (e.inputs.map fun (t,i) => param t i))]
  toJson (ctor :: methods ++ events ++ errors.map ErrorDecl.json)

def Interface.json (a : Interface) : Json := a.jsonWithErrors []

end FormalEVM.DSL.Fixed
