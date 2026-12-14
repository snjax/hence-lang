import FormalEVM.DSL.Property
import FormalEVM.DSL.Source.Json

open Lean FormalEVM
namespace FormalEVM.DSL
deriving instance ToJson for Ty, Mutability, Expr, Dependency, Policy, Signature, Interaction,
  Notice, Change, Clause, Rule, Method, Invariant, Event, ErrorDef, Contract, Source.Program
end FormalEVM.DSL

def main (paths : List String) : IO Unit := do
  let query :: inputs := paths | throw (IO.userError "missing query file")
  let q := (← IO.FS.readBinFile query).data.toList.map UInt8.toNat
  for path in inputs do
    let raw := (← IO.FS.readBinFile path).data.toList.map UInt8.toNat
    let .ok p := DSL.Source.parse raw | throw (IO.userError "invalid DSL")
    let .ok e := DSL.Property.parse raw q | throw (IO.userError "invalid observable")
    IO.println (Json.mkObj [("ast", toJson p), ("abi", p.abiJson), ("measure", toJson e)]).compress
