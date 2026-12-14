import FormalEVM.Proof.Inventory.Json

def main (paths : List String) : IO Unit := do
  for path in paths do
    let src ← IO.FS.readBinFile path
    IO.println (FormalEVM.DSL.Inventory.describe (src.data.toList.map UInt8.toNat))
