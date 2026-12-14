import FormalEVM.IR.Auto.Spec
import FormalEVM.DSL.Source.Json

open Lean FormalEVM
namespace FormalEVM.DSL
deriving instance ToJson for Ty, Mutability, Expr, Dependency, Policy, Signature, Interaction,
  Notice, Change, Clause, Rule, Method, Invariant, Event, ErrorDef, Contract, Source.Program
end FormalEVM.DSL

def main (paths : List String) : IO Unit := do
  for path in paths do
    let bytes ← IO.FS.readBinFile path
    let .ok p := DSL.Source.parse (bytes.data.toList.map UInt8.toNat)
      | throw (IO.userError s!"{path}: invalid DSL")
    IO.println (Json.mkObj [("ast", toJson p), ("abi", p.abiJson),
      ("eventTags", toJson (p.contract.events.map IR.Auto.eventTag)),
      ("errorTags", toJson (p.contract.errors.map IR.Auto.errorTag)),
      ("selectors", toJson (p.contract.methods.map fun m => EVM.methodID m.toSignature.canonical))]).compress
