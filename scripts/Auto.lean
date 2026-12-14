import FormalEVM.IR.Auto.Spec
import FormalEVM.DSL.Source.Factory

open Lean FormalEVM
namespace FormalEVM.DSL
deriving instance ToJson for Ty, Mutability, Expr, Dependency, Policy, Signature, Interaction,
  Notice, Change, Clause, Rule, Method, Invariant, Event, ErrorDef, Contract, Source.Program
end FormalEVM.DSL

def main (paths : List String) : IO Unit := do
  for path in paths do
    let bytes ← IO.FS.readBinFile path
    let raw := bytes.data.toList.map UInt8.toNat
    let (p,abi,extra) ← match DSL.Source.parse raw with
      | .ok p => pure (p,p.abiJson,[])
      | .error _ => do
        let .ok f := DSL.Source.Factory.parse raw | throw (IO.userError s!"{path}: invalid DSL")
        pure (f.program,f.abiJson,[("constructor",toJson f.entry)])
    IO.println (Json.mkObj ([("ast", toJson p), ("abi", abi),
      ("eventTags", toJson (p.contract.events.map IR.Auto.eventTag)),
      ("errorTags", toJson (p.contract.errors.map IR.Auto.errorTag)),
      ("selectors", toJson (p.contract.methods.map fun m => EVM.methodID m.toSignature.canonical))] ++ extra)).compress
