import Hence.Core.Spec.Export
import Hence.Core.Spec.Import

/- Usage: lake env lean --run scripts/core_spec.lean [--check | --reverts | --readings | --source | --properties | --version] [--json] [--causes] [--contract=NAME] FILE.hence ...
   Prints the parsed specification as JSON. With --check only reports whether the
   files are valid, with --reverts lists every revert condition of every method,
   with --readings the conditions that are read with more parentheses than written, and values such as a / b * c.
   --json changes the output of these three to one JSON value for each source.
   --causes adds to each reason of --reverts --json when it holds, in the terms of the JSON specification: the branches
   on the way and what fails there. Several places in one line can have the same text. Lines count in the joined text.
   --source prints the file together with everything it imports as one source.
   --properties reads files of properties and prints for each one JSON value with
   that source, the number of lines that every file has in it, its readings, and for each property the
   specification and the rules of its claims.
   --version prints the specification with who may upgrade it, what an upgrade does, its readings and its files
   with the number of lines that each has in the joined text.
   --contract=NAME takes this contract of the file. Without it the last one is the subject.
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

/-- What `Revert.Holds` in Explained.lean says about a reason, for tests that play calls. -/
def cause (r : Revert) : Lean.Json :=
  let list := fun (xs : List Lean.Json) => Lean.Json.arr xs.toArray
  let failure : List Lean.Json := match r.cause with
    | .arguments _ => ["arguments"]
    | .ether => ["ether"]
    | .static => ["static"]
    | .reentry _ => ["reentry"]
    | .require test => ["require",test.json]
    | .undefined o x y => ["undefined",(Expr.op o x y).json]
    | .unsolvable k _ _ test => ["unsolvable",match k with | .only => "only" | .least => "least" | .greatest => "greatest",test.json]
    | .large _ _ limit e => ["large",.num limit,e.json]
    | .call m target => ["call",m.canonical,target.json]
    | .send target _ => ["send",target.json]
    | .create contract => ["create",contract]
    | .uncovered t keys e => ["uncovered",t,list (keys.map Expr.json),e.json]
    | .outside t keys ty => ["outside",t,list (keys.map Expr.json),match ty.bound with | some n => .num n | none => .null]
    | .unbalanced t keys _ => ["unbalanced",t,list (keys.map Expr.json)]
  .mkObj [("path",list (r.path.map fun b => list [b.test.json,b.taken])),("cause",list failure)]

/-- The output of --reverts --json, where each reason of the specification has its `causes`. -/
def withCauses (p : Hence.Core.Spec) (rows : Lean.Json) : Lean.Json := Id.run do
  let mut out := #[]
  for (m,(_,rs)) in (rows.getArr?.toOption.getD #[]).toList.zip p.remaining do
    let known := rs.map fun r => (Lean.Json.str r.cause.kind,Lean.Json.str (r.condition p),if r.line == 0 then .null else Lean.Json.num r.line,cause r)
    let mine := ((m.getObjVal? "reverts").toOption.bind (·.getArr?.toOption)).getD #[]
    let field := fun (row : Lean.Json) name => (row.getObjVal? name).toOption.getD .null
    let causes : Lean.Json → List Lean.Json := fun row => match known.filter fun (k,c,n,_) => k == field row "kind" && c == field row "condition" && n == field row "line" with
      -- not a reason of `Reverts.lean`, see `Method.refused`
      | [] => if field row "kind" == "external-call" then [.mkObj [("path",.arr #[]),("cause",.arr #["handover"])]] else []
      | rs => rs.map fun (_,_,_,e) => e
    out := out.push <| m.setObjVal! "reverts" <| .arr <| mine.map fun row => row.setObjVal! "causes" (.arr (causes row).toArray)
  return .arr out

/-- Why the files cannot be read, at the import that asks for the one that is no text. -/
partial def unreadable (path : System.FilePath) : IO (Option Fault) := do
  let folder := path.parent.getD "."
  let main := path.fileName.getD ""
  let rec go (done : List String) : List (String × String × Nat × String) → IO (Option Fault)
    | [] => return none
    | (name,asked,line,said) :: rest => do
      if done.contains name || !(← (folder / name).pathExists) then go done rest
      else if ← (folder / name).isDir then return some (asked,line,s!"{said} is a folder")
      else match String.fromUTF8? (← IO.FS.readBinFile (folder / name)) with
        | none => return some (asked,line,s!"{said} is not a text in UTF-8")
        | some text => go (name :: done) ((File.mk name text).imports.map (fun (x,n) => (resolve name x,name,n,s!"\"{x}\"")) ++ rest)
  go [] [(main,main,1,"the source")]

/-- The files of a protocol for one of the readers. -/
def read {α} (reader : List File → Except Fault α) (path : String) : IO (Except Fault α) := do
  if let some e ← unreadable path then return .error e
  return reader (← readFiles path)

def main (args : List String) : IO UInt32 := do
  let has := args.contains
  let wanted := args.findSome? fun a => (a.dropPrefix? "--contract=").map (·.toString)
  let mut failed := false
  let fault := fun file (name,line,message) =>
    if has "--json" then
      IO.println (Lean.Json.mkObj [("source",shown file name),("ok",false),("line",.num line),("message",message)]).compress
    else if has "--check" then IO.println s!"no  {shown file name}: line {line}: {message}"
    else IO.eprintln s!"{shown file name}: line {line}: {message}"
  for file in args.filter (!·.startsWith "--") do
    if has "--properties" then
      match ← read readProperties file with
      | .error e => failed := true; fault file e
      | .ok (xs,j) =>
        let rules := fun (x : Property) => {x.spec with
          invariants := x.claims.map fun (c : Claim) => ({line := c.line, rule := c.rule} : Invariant)}
        IO.println (Lean.Json.mkObj [("source",j.text),("files",files file j),("readings",readings j),
          ("properties",.arr (xs.map fun x => .mkObj [("name",x.name),("spec",x.spec.json),
            ("claims",(rules x).json.getObjValD "invariants")]).toArray)]).compress
      continue
    if has "--version" then
      match ← read readVersion file with
      | .error e => failed := true; fault file e
      | .ok (v,j) => IO.println ((v.json.setObjVal! "readings" (readings j)).setObjVal! "files" (files file j)).compress
      continue
    match ← read (match wanted with | some n => parseNamed n | none => parseFiles) file with
    | .error e => failed := true; fault file e
    | .ok (p,j) =>
      let place := fun n => let (name,n) := j.locate n; (if shown file name == file then none else some (shown file name),n)
      if has "--source" then IO.println j.text
      else if has "--check" then
        if has "--json" then IO.println (Lean.Json.mkObj [("source",file),("ok",true)]).compress
        else IO.println s!"ok  {file}"
      else if has "--reverts" then
        if has "--causes" then IO.println (withCauses p (p.revertsJson fun n => (none,n))).compress
        else if has "--json" then IO.println (p.revertsJson place).compress
        else for row in p.explain (fun n => match place n with
          | (none,n) => s!"line {n}"
          | (some f,n) => s!"{f}, line {n}") do IO.println row
      else if has "--readings" then
        if has "--json" then IO.println (readings j).compress
        else for (name,line,text) in j.readings do IO.println s!"{shown file name}, line {line}: {text}"
      else IO.println p.json.pretty
  return if failed then 1 else 0
