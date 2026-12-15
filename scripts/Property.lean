import FormalEVM.DSL.FactoryProperty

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
    let result ← match DSL.Source.parse raw with
      | .ok p => do
        let .ok e := DSL.Property.parse raw q | throw (IO.userError "invalid observable")
        pure <| Json.mkObj [("ast", toJson p), ("abi", p.abiJson), ("measure", toJson e)]
      | .error _ => do
        let .ok f := DSL.Source.Factory.parse raw | throw (IO.userError "invalid DSL")
        let .ok e := DSL.Property.Factory.parse raw q | throw (IO.userError "invalid observable")
        pure <| Json.mkObj [("ast", toJson f.program), ("abi", f.abiJson),
                            ("constructor", toJson f.entry), ("measure", toJson e)]
    IO.println result.compress
