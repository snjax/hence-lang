import Hence.Automation.Discovery
import Hence.Automation.Ambiguity

/- Flush the same first record as HenceCLI before starting any optional work.
   Only the scalar branch that supplied that record can answer a probe. -/
def main (args : List String) : IO Unit := do
  let file :: _ := args | throw (IO.userError "expected one input")
  let raw := (← IO.FS.readBinFile file).data.toList.map UInt8.toNat
  let selected := Hence.Automation.Discovery.discover raw true (args.contains "--indexed")
  IO.println selected.info.compress
  (← IO.getStdout).flush
  let some contract := selected.scalarContract | return
  if (← (← IO.getStdin).getLine) == "probe\n" then
    IO.println (Hence.DSL.Diagnostic.reportJson contract).compress
