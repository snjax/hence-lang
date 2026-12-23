import Hence.Automation.Discovery

open Hence.Automation.Discovery

def main (args : List String) : IO Unit := do
  let (file, candidate) ← match args.filter (· != "--indexed") with
    | [file] => pure (file, false)
    | [file, "--candidate"] => pure (file, true)
    | _ => throw (IO.userError "expected one input and optional --candidate")
  let raw ← IO.FS.readBinFile file
  IO.println (discover (raw.data.toList.map UInt8.toNat) candidate (args.contains "--indexed")).info.compress
