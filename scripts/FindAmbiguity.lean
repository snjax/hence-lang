import Hence.Automation.Ambiguity

def main (paths : List String) : IO Unit := do
  for path in paths do
    let raw := (← IO.FS.readBinFile path).data.toList.map UInt8.toNat
    let .ok p := Hence.DSL.Source.parse raw | throw (IO.userError "invalid DSL")
    IO.println (Hence.DSL.Diagnostic.reportJson p.contract).compress
