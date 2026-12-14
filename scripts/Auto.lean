import FormalEVM.IR.Auto.Export

open Lean FormalEVM

def main (paths : List String) : IO Unit := do
  for path in paths do
    let bytes ← IO.FS.readBinFile path
    let raw := bytes.data.toList.map UInt8.toNat
    let parsed ← match DSL.Source.parse raw with
      | .ok p => pure (IR.Auto.exportJson p)
      | .error _ => do
        let .ok f := DSL.Source.Factory.parse raw | throw (IO.userError s!"{path}: invalid DSL")
        pure (IR.Auto.exportJson f.program f.entry)
    IO.println parsed.compress
