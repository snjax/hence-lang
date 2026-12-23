import Hence.Core.Spec.Export

/- Usage: lake env lean --run scripts/core_spec.lean [--check] FILE.hence ...
   Prints the parsed specification as JSON. With --check only reports the result. -/
def main (args : List String) : IO UInt32 := do
  let check := args.contains "--check"
  let mut failed := false
  for file in args.filter (· != "--check") do
    match Hence.Core.Spec.parse (← IO.FS.readFile file) with
    | .error e =>
      failed := true
      if check then IO.println s!"no  {file}: {e}" else IO.eprintln s!"{file}: {e}"
    | .ok p => IO.println (if check then s!"ok  {file}" else p.json.pretty)
  return if failed then 1 else 0
