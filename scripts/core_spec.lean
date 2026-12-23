import Hence.Core.Spec.Export

/- Usage: lake env lean --run scripts/core_spec.lean [--check | --reverts] [--json] [--join] FILE.hence ...
   Prints the parsed specification as JSON. With --check only reports whether the
   files are valid, with --reverts lists every revert condition of every method.
   --json changes the output of these two to one JSON value for each source.
   With --join the files form one source: the last contract may extend or create
   the contracts of the other files. The exit code is 1 if a source is invalid. -/

/-- Splits "line 7: message". -/
def located (e : String) : Lean.Json × String :=
  match (e.dropPrefix? "line ").map (·.toString.splitOn ": ") with
  | some (n :: rest@(_ :: _)) => match n.toNat? with
    | some n => (.num n,String.intercalate ": " rest)
    | none => (.null,e)
  | _ => (.null,e)

def main (args : List String) : IO UInt32 := do
  let has := args.contains
  let mut failed := false
  let files := args.filter (!·.startsWith "--")
  let sources ← files.mapM fun f => do return (f, ← IO.FS.readFile (System.FilePath.mk f))
  let sources := if has "--join" then
      [(String.intercalate " + " files,String.intercalate "\n" (sources.map Prod.snd))]
    else sources
  for (file,source) in sources do
    match Hence.Core.Spec.parse source with
    | .error e =>
      failed := true
      if has "--json" then
        let (line,message) := located e
        IO.println (Lean.Json.mkObj [("source",file),("ok",false),("line",line),("message",message)]).compress
      else if has "--check" then IO.println s!"no  {file}: {e}"
      else IO.eprintln s!"{file}: {e}"
    | .ok p =>
      if has "--check" then
        if has "--json" then IO.println (Lean.Json.mkObj [("source",file),("ok",true)]).compress
        else IO.println s!"ok  {file}"
      else if has "--reverts" then
        if has "--json" then IO.println p.revertsJson.compress
        else for row in p.explain do IO.println row
      else IO.println p.json.pretty
  return if failed then 1 else 0
