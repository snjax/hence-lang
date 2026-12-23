import Hence.Core.Spec.Export
import Hence.Core.Spec.Reverts

/- Usage: lake env lean --run scripts/core_spec.lean [--check | --reverts] FILE.hence ...
   Prints the parsed specification as JSON. With --check only reports whether the
   files are valid, with --reverts lists every revert condition of every method. -/
def main (args : List String) : IO UInt32 := do
  let has := args.contains
  let mut failed := false
  for file in args.filter (!·.startsWith "--") do
    match Hence.Core.Spec.parse (← IO.FS.readFile file) with
    | .error e =>
      failed := true
      if has "--check" then IO.println s!"no  {file}: {e}" else IO.eprintln s!"{file}: {e}"
    | .ok p =>
      if has "--check" then IO.println s!"ok  {file}"
      else if has "--reverts" then for row in p.explain do IO.println row
      else IO.println p.json.pretty
  return if failed then 1 else 0
