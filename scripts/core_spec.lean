import Hence.Core.Spec.Export
import Hence.Core.Spec.Import

/- Usage: lake env lean --run scripts/core_spec.lean [--check | --reverts | --source | --properties | --version] [--json] FILE.hence ...
   Prints the parsed specification as JSON. With --check only reports whether the
   files are valid, with --reverts lists every revert condition of every method.
   --json changes the output of these two to one JSON value for each source.
   --source prints the file together with everything it imports as one source.
   --properties reads files of properties and prints for each one JSON value with
   that source and the number of lines that every file has in it.
   --version prints the specification with who may upgrade it and what an upgrade does.
   The exit code is 1 if a source is invalid. -/

open Hence.Core.Spec Hence.Core.Spec.Import

/-- A file of the protocol as seen from the working folder. -/
def shown (main name : String) : String :=
  if some name == (main.splitOn "/").getLast? then main else resolve main name

def main (args : List String) : IO UInt32 := do
  let has := args.contains
  let mut failed := false
  let fault := fun file (name,line,message) =>
    if has "--json" then
      IO.println (Lean.Json.mkObj [("source",shown file name),("ok",false),("line",.num line),("message",message)]).compress
    else if has "--check" then IO.println s!"no  {shown file name}: line {line}: {message}"
    else IO.eprintln s!"{shown file name}: line {line}: {message}"
  for file in args.filter (!·.startsWith "--") do
    if has "--properties" then
      match readProperties (← readFiles file) with
      | .error e => failed := true; fault file e
      | .ok (_,j) => IO.println (Lean.Json.mkObj [("source",j.text),
          ("files",.arr (j.parts.map fun (n,k) => .arr #[shown file n,k]).toArray)]).compress
      continue
    if has "--version" then
      match readVersion (← readFiles file) with
      | .error e => failed := true; fault file e
      | .ok (v,_) => IO.println v.json.compress
      continue
    match parseFiles (← readFiles file) with
    | .error e => failed := true; fault file e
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
