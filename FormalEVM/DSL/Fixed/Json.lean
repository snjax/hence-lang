import FormalEVM.DSL.Fixed.Core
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

def Interface.json (a : Interface) : Json :=
  let ctor := Json.mkObj [("type","constructor"),("stateMutability","nonpayable"),
    ("inputs",toJson (a.constructor.map fun t => param t))]
  let methods := a.methods.map Header.json
  let events := a.events.map fun e =>
    Json.mkObj [("type","event"),("name",toJson e.name),("anonymous",toJson false),
      ("inputs",toJson (e.inputs.map fun (t,i) => param t i))]
  toJson (ctor :: methods ++ events)

end FormalEVM.DSL.Fixed
