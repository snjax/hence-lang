import FormalEVM.IR.Checked.Prepared.Json

open FormalEVM.DSL.Source.Prepared

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected one input")
  let raw := (← IO.FS.readBinFile file).data.toList.map UInt8.toNat
  match parse raw with
  | .error e => throw (IO.userError e)
  | .ok s => IO.println (describe s).compress
