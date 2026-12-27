import Hence.Core.Spec.Source
import Hence.Core.Spec.Reading

/-!
A protocol in several files. `import "Exchange.hence"` at the top of a file
makes the contracts of the other file available. The files are written one
after the other, each one behind the files it imports, and read as one source,
so an import has no meaning beyond the text it stands for.
-/
namespace Hence.Core.Spec.Import

/-- The name says how to reach the file from the folder of the main file. -/
structure File where
  name : String
  text : String
  deriving Repr, DecidableEq

/-- A file, a line in it and what is wrong there. -/
abbrev Fault := String × Nat × String

/-- The imports with their lines. Only comments and empty lines may come before
    or between them. -/
def File.imports (f : File) : List (String × Nat) := go 1 (f.text.splitOn "\n")
where
  go (n : Nat) : List String → List (String × Nat)
    | [] => []
    | line :: rest =>
      let line := line.trimAscii.toString
      if line.isEmpty || line.startsWith "//" then go (n+1) rest
      else match line.splitOn "\"" with
        | [word,name,after] =>
          let after := after.trimAscii.toString
          if word.trimAscii.toString == "import" && (after.isEmpty || after.startsWith "//") then
            (name,n) :: go (n+1) rest
          else []
        | _ => []

/-- `name` as written in the file `base`, seen from the main file. -/
def resolve (base name : String) : String :=
  let folder := (base.splitOn "/").dropLast
  let step (path : List String) (part : String) : List String := match part, path.getLast? with
    | ".", _ | "", _ => path
    | "..", some last => if last == ".." then path ++ [part] else path.dropLast
    | _, _ => path ++ [part]
  String.intercalate "/" ((name.splitOn "/").foldl step folder)

/-- The file after everything it imports, without repetitions. `open_` are the files on the way. -/
def collect (files : List File) : Nat → List String → List File → File → Except Fault (List File)
  | 0, _, _, f => throw (f.name,1,"too many files")
  | fuel+1, open_, done, f => do
    if done.any (·.name == f.name) then return done
    let done ← f.imports.foldlM (fun done (x,line) => do
      let name := resolve f.name x
      if (f.name :: open_).contains name then throw (f.name,line,s!"{x} and this file import each other")
      let some g := files.find? (·.name == name) | throw (f.name,line,s!"no file {x}")
      collect files fuel (f.name :: open_) done g) done
    return done ++ [f]

/-- One source for the main file and all others. -/
structure Joined where
  text : String
  /-- The files in the order of the text, with the number of their lines. -/
  parts : List (String × Nat)

/-- The lines of a file. An `import` becomes an empty one. -/
def File.lines (f : File) : List String :=
  let imports := f.imports.map (·.2)
  (f.text.splitOn "\n").zipIdx.map fun (line,k) => if imports.contains (k+1) then "" else line

/-- The first file is the main one. -/
def join (files : List File) : Except Fault Joined := do
  let some main := files.head? | throw ("",1,"no file")
  let parts := (← collect files 256 [] [] main).map fun f => (f.name,f.lines)
  return ⟨String.intercalate "\n" (parts.flatMap (·.2)),parts.map fun (name,lines) => (name,lines.length)⟩

/-- The file and the line in it for a line of the whole text. -/
def Joined.locate (j : Joined) (line : Nat) : String × Nat := go line j.parts
where
  go (line : Nat) : List (String × Nat) → String × Nat
    | [] => ("",line)
    | [(name,_)] => (name,line)
    | (name,count) :: rest => if line ≤ count then (name,line) else go (line - count) rest

/-- The conditions that are read with more parentheses than written: for each one the file, the line in it
    and the reading. -/
def Joined.readings (j : Joined) : List (String × Nat × String) := match Surface.tokens j.text with
  | .ok words => (Surface.Reading.scan words).map fun r => let (name,line) := j.locate r.line; (name,line,r.text)
  | .error _ => []

/-- Splits "line 7: message". -/
def located (e : String) : Option (Nat × String) := do
  let rest ← e.dropPrefix? "line "
  let n :: message@(_ :: _) := rest.toString.splitOn ": " | none
  return (← n.toNat?,String.intercalate ": " message)

/-- The contracts that a body creates. -/
def creates : Body → List String
  | .stop | .ret _ => []
  | .step _ _ (.create name ..) rest => name :: creates rest
  | .step _ _ _ rest => creates rest
  | .branch _ _ yes no rest => creates yes ++ creates no ++ creates rest
  | .inline _ _ _ _ body rest => creates body ++ creates rest

/-- `parse` looks at the subject and at what it extends. The other contracts have
    to be valid too, unless they are only a base that lacks a part. -/
def others (text : String) : Except String Unit := do
  let all ← Surface.parse text
  let read := all.map fun c => (c,Resolve.locate c.line (Resolve.contract all c))
  let created := read.flatMap fun
    | (_,.ok p) => (p.creation :: p.methods ++ p.receive.toList).flatMap (creates ·.body)
    | _ => []
  for (c,p) in read do
    if let .error e := p then
      if created.contains c.name || !all.any (·.base == some c.name) then throw e

/-- A message about two lines names the second one too. This one counts in the text of all files as well. -/
private def Joined.second (j : Joined) (file message : String) : String :=
  String.intercalate "line " <| (message.splitOn "line ").zipIdx.map fun (part,i) =>
    let digits := (part.takeWhile Char.isDigit).toString
    match digits.toNat? with
    | some n => if i == 0 then part else
      let (name,line) := j.locate n
      s!"{line}{if name == file then "" else s!" of {name}"}{part.drop digits.length}"
    | none => part

/-- Errors belong to the file and the line where they stand. -/
private def reading {α} (files : List File) (read : String → Except String α) : Except Fault (α × Joined) := do
  let j ← join files
  match read j.text with
  | .ok a => return (a,j)
  | .error e =>
    let (line,message) := (located e).getD (1,e)
    let (name,line) := j.locate line
    throw (name,line,j.second name message)

/-- Read a protocol. The last contract of the first file is the subject. -/
def parseFiles (files : List File) : Except Fault (Spec × Joined) :=
  reading files fun text => do let p ← parse text; others text; return p

/-- The contracts of a source, each with the file in which it stands. -/
def contracts (files : List File) : Except Fault (List (String × String)) := do
  let (xs,j) ← reading files Surface.parse
  return xs.map fun c => (c.name,(j.locate c.line).1)

/-- Read the contract of this name in the first file. -/
def parseNamed (name : String) (files : List File) : Except Fault (Spec × Joined) :=
  reading files fun text => do let p ← Spec.parseNamed name text; others text; return p

/-- Read a file of properties with the contracts that it imports. -/
def readProperties (files : List File) : Except Fault (List Property × Joined) := do
  let (xs,j) ← reading files properties
  -- The joined text has the contracts too, so each file is asked by itself.
  for f in files do
    if let .ok own := Surface.read (String.intercalate "\n" f.lines) then
      if let some (line,e) := own.misplaced.bind located then throw (f.name,line,e)
  if xs.isEmpty then throw ((files.head?.map (·.name)).getD "",1,"expected a property")
  return (xs,j)

/-- Read a protocol with its upgrade, see `version`. -/
def readVersion (files : List File) : Except Fault (Version × Joined) :=
  reading files fun text => do let v ← version text; others text; return v

/-- The main file and all files it needs, with names seen from its folder. -/
partial def readFiles (path : System.FilePath) : IO (List File) := do
  let folder := path.parent.getD "."
  let rec go (done : List File) : List String → IO (List File)
    | [] => return done.reverse
    | name :: rest => do
      if done.any (·.name == name) then go done rest
      -- A missing file is reported where it is imported.
      else if !(← (folder / name).pathExists) && !done.isEmpty then go done rest
      else
        let f : File := ⟨name,← IO.FS.readFile (folder / name)⟩
        go (f :: done) (f.imports.map (resolve name ·.1) ++ rest)
  go [] [path.fileName.getD ""]

end Hence.Core.Spec.Import
