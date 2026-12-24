import Hence.Core.Spec.Export
import Hence.Core.Spec.Import

/- Usage: lake env lean --run scripts/core_spec.lean [--check | --reverts | --readings | --source | --properties | --version] [--json] FILE.hence ...
   Prints the parsed specification as JSON. With --check only reports whether the
   files are valid, with --reverts lists every revert condition of every method,
   with --readings the conditions that are read with more parentheses than written, and values such as a / b * c.
   --json changes the output of these three to one JSON value for each source.
   --source prints the file together with everything it imports as one source.
   --properties reads files of properties and prints for each one JSON value with
   that source, the number of lines that every file has in it and its readings.
   --version prints the specification with who may upgrade it, what an upgrade does, its readings and its files
   with the number of lines that each has in the joined text.
   The exit code is 1 if a source is invalid. -/

open Hence.Core.Spec Hence.Core.Spec.Import

/-- A file of the protocol as seen from the working folder. -/
def shown (main name : String) : String :=
  if some name == (main.splitOn "/").getLast? then main else resolve main name

/-- The files are named as seen from the folder of the source, wherever it is. -/
def readings (j : Joined) : Lean.Json :=
  .arr ((j.readings.map fun (name,line,text) =>
    Lean.Json.mkObj [("file",.str name),("line",line),("reading",.str text)]).toArray)

/-- The files in the order of the joined text, with the number of their lines. The last one is the source. -/
def files (main : String) (j : Joined) : Lean.Json := .arr (j.parts.map fun (n,k) => .arr #[shown main n,k]).toArray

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
          ("files",files file j),("readings",readings j)]).compress
      continue
    if has "--version" then
      match readVersion (← readFiles file) with
      | .error e => failed := true; fault file e
      | .ok (v,j) => IO.println ((v.json.setObjVal! "readings" (readings j)).setObjVal! "files" (files file j)).compress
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
      else if has "--readings" then
        if has "--json" then IO.println (readings j).compress
        else for (name,line,text) in j.readings do IO.println s!"{shown file name}, line {line}: {text}"
      else IO.println p.json.pretty
  return if failed then 1 else 0
