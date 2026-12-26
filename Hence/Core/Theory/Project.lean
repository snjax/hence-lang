import Lean
import Hence.Core.Spec.Import

/-!
The files of a user. scripts/core_theorem.py compiles them and names the folder
of the project, from which the path of every source counts.
-/
namespace Hence.Core.Theory
open Lean Elab Command

register_option hence.root : String := {
  defValue := ""
  descr := "The folder of the project. Without it the folder in which Lean was started." }

/-- A source with everything that it imports, as one text. The message tells the program which files it has to compare
before it uses the compiled file again. -/
def source (name : Ident) (file : TSyntax `str) : CommandElabM (String × Core.Spec) := do
  let root := hence.root.get (← getOptions)
  let path : System.FilePath := if root.isEmpty then file.getString else root / file.getString
  unless ← path.pathExists do throwErrorAt file "no such file: {file.getString}. The path counts from the folder of the project"
  let files ← try Spec.Import.readFiles path catch e => throwErrorAt file "{file.getString} cannot be read: {e.toMessageData}"
  -- the names count from the folder of the source, and the program wants them from that of the project
  let away := Spec.Import.resolve file.getString
  let names := files.map fun f => away f.name
  let row := Json.mkObj [("name",toString ((← getCurrNamespace) ++ name.getId)),("file",file.getString),("files",toJson names)]
  match Spec.Import.parseFiles files with
  | .error (f,line,why) => throwErrorAt file "{away f}, line {line}: {why}"
  | .ok (spec,joined) =>
    logInfoAt name m!"hence-source {row.compress}"
    return (joined.text,spec)

/-- The last command of every file that scripts/core_theorem.py compiles. It says where the theorems stand, and writes the module.
`lean -o` writes nothing if there is an error in the file. Here the other theorems of the file can still be used and checked:
what failed stands in the result with `sorry`. -/
elab "hence_compiled " out:str : command => do
  let env ← getEnv
  let mut rows := #[]
  for (n,info) in env.constants.map₂.toList do
    unless info.isTheorem do continue
    let some r ← findDeclarationRanges? n | continue
    rows := rows.push <| Json.mkObj [("name",toString (privateToUserName n)),("line",r.range.pos.line),("column",r.range.pos.column),
      ("last",r.range.endPos.line),("doc",toJson (← findDocString? env n))]
  logInfo m!"hence-theorems {(Json.arr rows).compress}"
  writeModule env out.getString

end Hence.Core.Theory
