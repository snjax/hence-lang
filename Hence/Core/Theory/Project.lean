import Lean
import Hence.Core.Spec.Import

/-!
The files of a user. scripts/core_theorem.py compiles a copy of each and says
where the file itself stands, since the path of a source counts from there.
-/
namespace Hence.Core.Theory
open Lean Elab Command

register_option hence.folder : String := {
  defValue := ""
  descr := "The folder from which `hence_import` finds its sources. Without it that of the file." }

/-- A source with everything that it imports, as one text. The first message tells the program which files it has to compare
before it uses the compiled file again, and the second in which file a line of this text stands. An editor shows neither. -/
def source (name : Ident) (file : TSyntax `str) : CommandElabM (String × Core.Spec) := do
  let given := hence.folder.get (← getOptions)
  let own := (System.FilePath.mk (← getFileName)).parent.getD "."
  let folder : System.FilePath := if given.isEmpty then own else given
  let path := folder / file.getString
  let tell (kind : String) (row : Json) : CommandElabM Unit := unless given.isEmpty do logInfoAt name m!"hence-{kind} {row.compress}"
  -- Without the message about the source, which stands below, the program does not know which files can repair this import.
  tell "import" (.str file.getString)
  unless ← path.pathExists do throwErrorAt file "no such file: {file.getString}. The path counts from the folder of the file with this line"
  let files ← try Spec.Import.readFiles path catch e => throwErrorAt file "{file.getString} cannot be read: {e.toMessageData}"
  -- the names count from the folder of the source, and here they count from that of the file
  let away := Spec.Import.resolve file.getString
  let row := Json.mkObj [("name",toString ((← getCurrNamespace) ++ name.getId)),("file",file.getString),("files",toJson (files.map (away ·.name)))]
  match Spec.Import.parseFiles files with
  | .error (f,line,why) => throwErrorAt file "{away f}, line {line}: {why}"
  | .ok (spec,joined) =>
    tell "source" row
    let parts := joined.parts.map fun (f,lines) => Json.arr #[away f,lines]
    tell "lines" (.mkObj [("contract",spec.name),("parts",.arr parts.toArray)])
    return (joined.text,spec)

/-- The last command of every file that scripts/core_theorem.py compiles. It says where the theorems stand, and writes the module.
`lean -o` writes nothing if there is an error in the file. Here the other theorems of the file can still be used and checked:
what failed stands in the result with `sorry`. -/
elab "hence_compiled " out:str : command => do
  let env ← getEnv
  let mut rows := #[]
  for (n,info) in env.constants.map₂.toList do
    unless info.isTheorem do continue
    let open_ := (← liftCoreM (collectAxioms n)).contains ``sorryAx
    let some r ← findDeclarationRanges? n | continue
    rows := rows.push <| Json.mkObj [("name",toString (privateToUserName n)),("line",r.range.pos.line),("column",r.range.pos.column),
      ("last",r.range.endPos.line),("open",open_),("unclear",info.type.hasSorry),("doc",toJson (← findDocString? env n))]
  let states := env.constants.map₂.toList.filterMap fun (n,_) => match n with
    | .str spec "State" => if env.contains (spec ++ `spec) then some (toString n,toJson (getStructureFields env n)) else none
    | _ => none
  logInfo m!"hence-names {(Json.mkObj states).compress}"
  logInfo m!"hence-theorems {(Json.arr rows).compress}"
  writeModule env out.getString

end Hence.Core.Theory
