import Hence.Core.Spec.Export
import Hence.Core.Spec.Import

/- Usage: lake env lean --run scripts/core_spec.lean [--check | --reverts | --source] [--json] FILE.hence ...
   Prints the parsed specification as JSON. With --check only reports whether the
   files are valid, with --reverts lists every revert condition of every method.
   --json changes the output of these two to one JSON value for each source.
   --source prints the file together with everything it imports as one source.
   The exit code is 1 if a source is invalid. -/

open Hence.Core.Spec Hence.Core.Spec.Import

/-- An imported file as seen from the working folder. -/
def shown (main name : String) : String :=
  let folder := String.intercalate "/" (main.splitOn "/").dropLast
  if folder.isEmpty then name else s!"{folder}/{name}"

def main (args : List String) : IO UInt32 := do
  let has := args.contains
  let mut failed := false
  for file in args.filter (!·.startsWith "--") do
    match parseFiles (← readFiles file) with
    | .error (name,line,message) =>
      failed := true
      let at' := if shown file name == file then file else shown file name
      if has "--json" then
        IO.println (Lean.Json.mkObj [("source",at'),("ok",false),("line",.num line),("message",message)]).compress
      else if has "--check" then IO.println s!"no  {at'}: line {line}: {message}"
      else IO.eprintln s!"{at'}: line {line}: {message}"
    | .ok (p,j) =>
      let place := fun n => let (name,n) := j.locate n; (if shown file name == file then none else some (shown file name),n)
      if has "--source" then IO.println j.text
      else if has "--check" then
        if has "--json" then IO.println (Lean.Json.mkObj [("source",file),("ok",true)]).compress
        else IO.println s!"ok  {file}"
      else if has "--reverts" then
        if has "--json" then IO.println (p.revertsJson place).compress
        else for row in p.explain (fun n => match place n with
          | (none,n) => s!"line {n}"
          | (some f,n) => s!"{f}, line {n}") do IO.println row
      else IO.println p.json.pretty
  return if failed then 1 else 0
