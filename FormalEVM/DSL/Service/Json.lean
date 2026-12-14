import FormalEVM.DSL.Service.Core
import FormalEVM.DSL.Source.Json

namespace FormalEVM.DSL.Service
open Lean

private def abiWords (ts : List Ty) : Json :=
  toJson (ts.map (fun t => Json.mkObj [("name",""), ("type",toJson t.abi)]))

def Entry.abiJson (e : Entry) : Json :=
  Json.mkObj [("type","function"), ("name",toJson e.name),
    ("stateMutability",if e.payable then "payable" else "nonpayable"),
    ("inputs",abiWords e.inputs), ("outputs",abiWords e.outputs)]

def Program.abiJson (p : Program) : Json :=
  let base := (abiJsonWith p.declarations.abi p.base.output).getArr?.toOption.getD #[]
  let n := p.base.contract.methods.length
  let empty := if p.receive.isSome then
    #[Json.mkObj [("type","receive"), ("stateMutability","payable")]] else #[]
  .arr (base.extract 0 n ++ (p.methods.map (·.abiJson)).toArray ++ empty ++ base.extract n base.size)

end FormalEVM.DSL.Service
