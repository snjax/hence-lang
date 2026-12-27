import Lean
import Hence.Core.Spec.Import
import Hence.Core.Theory.Silent
import Hence.Core.Theory.Words

/-!
The files of a user. scripts/core_theorem.py compiles a copy of each and says
where the file itself stands, since the path of a source counts from there.
-/
namespace Hence.Core.Theory
open Lean Elab Command

register_option hence.folder : String := {
  defValue := ""
  descr := "The folder from which `hence_import` finds its sources. Without it that of the file." }

/-- The methods that a body calls. -/
private def calls : Spec.Body → List String
  | .stop | .ret _ => []
  | .step _ _ (.call _ sig ..) rest => sig.name :: sig.canonical :: calls rest
  | .step _ _ _ rest => calls rest
  | .branch _ _ x y rest => calls x ++ calls y ++ calls rest
  | .inline _ _ _ _ x rest => calls x ++ calls rest

/-- All that a statement can name with a text: methods, fields, events and errors of the contract, and the methods that it calls. -/
def spoken (p : Core.Spec) : List String :=
  let methods := p.creation :: p.methods ++ p.receive.toList
  (["constructor","receive"] ++ p.methods.flatMap (fun m => [m.name,m.canonical]) ++ p.tables.map (·.name) ++ p.events.map (·.name) ++
    p.errors.map (·.name) ++ methods.flatMap (calls ·.body)).eraseDups

/-- A source with everything that it imports, as one text. The first message tells the program which files it has to compare
before it uses the compiled file again, and the second in which file a line of this text stands. An editor shows neither. -/
def source (contract name : Ident) (file : TSyntax `str) : CommandElabM (String × Core.Spec) := do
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
  let wanted := contract.getId.toString (escape := false)
  -- The name picks the contract. The last one of a file is only what `hence build` takes.
  if let .ok all := Spec.Import.contracts files then
    let main := (files.head?.map (·.name)).getD ""
    let own := (all.filter (·.2 == main)).map (·.1)
    unless own.contains wanted do
      let others := match all.find? (·.1 == wanted) with
        | some (_,f) => s!". {wanted} stands in {away f}, so import it from there"
        | none => match own with
          | [] => ""
          | n :: _ => s!". To call one of them {wanted} here, write for example: hence_import {n} as {wanted} from \"{file.getString}\""
      let has := match own with | [] => "It has no contract at all" | [n] => s!"It has only {n}" | ns => s!"It has {", ".intercalate ns}"
      throwErrorAt contract "{file.getString} has no contract {wanted}. {has}{others}"
  match Spec.Import.parseNamed wanted files with
  | .error (f,line,why) => throwErrorAt file "{away f}, line {line}: {why}"
  | .ok (spec,joined) =>
    -- `hence build` refuses it too. The histories have no creation that asks others, so a theorem about this source would be silent about each one.
    if let some (line,why) := spec.creation.body.refused.head? then
      let (f,line) := joined.locate line
      throwErrorAt file "{away f}, line {line}: {why}"
    tell "source" (row.setObjVal! "names" (toJson (spoken spec)) |>.setObjVal! "methods" (toJson (spec.methods.map (·.name))) |>.setObjVal! "contract" spec.name)
    let parts := joined.parts.map fun (f,lines) => Json.arr #[away f,lines]
    tell "lines" (.mkObj [("contract",spec.name),("parts",.arr parts.toArray)])
    return (joined.text,spec)

/-- The texts in a statement. A text that no contract knows is probably a mistake: a condition on calls of such a method is
always or never true. -/
def texts (e : Lean.Expr) : MetaM (List String) := do
  let (_,xs) ← (e.forEach fun e => do if let .lit (.strVal s) := e then modify (·.push s) : StateRefT (Array String) MetaM Unit).run #[]
  return xs.toList.eraseDups

/-- The words of a history and of its parts, for whoever misses one. -/
def words : List (Name × List Name) :=
  let call := [``Spec.Entered.caller,``Spec.Entered.paid,``Spec.Entered.time,``Spec.Entered.method,``Spec.Entered.input,``Spec.Entered.acts,``Spec.Entered.result]
  [(``Spec.Life,[``Spec.Life.now,``Spec.Life.start,``Spec.Life.calls,``Spec.Life.entries,``Spec.Life.others,``Spec.Life.gain,``Spec.Life.gainAfter,``Spec.Life.me,``Spec.Life.creator]),
    (``Spec.Entered,call),(``Spec.Call,call ++ [``Spec.Call.inside]),
    (``Spec.Ctx,[``Spec.Ctx.sender,``Spec.Ctx.self,``Spec.Ctx.value,``Spec.Ctx.balance,``Spec.Ctx.time]),
    (``Spec.Act,[``Spec.Act.request,``Spec.Act.reply]),(``Spec.Outcome,[``Spec.Outcome.state,``Spec.Outcome.values,``Spec.Outcome.logs])]

/-- The last command of every file that scripts/core_theorem.py compiles. It says where the theorems stand, and writes the module.
`lean -o` writes nothing if there is an error in the file. Here the other theorems of the file can still be used and checked:
what failed stands in the result with `sorry`. -/
elab "hence_compiled " out:str : command => do
  let env ← getEnv
  let mut rows := #[]
  let mut own := #[]
  for (n,info) in env.constants.map₂.toList do
    unless info.isTheorem do
      if let some r ← findDeclarationRanges? n then own := own.push (toString (privateToUserName n),toJson r.range.pos.line)
      continue
    let open_ := (← liftCoreM (collectAxioms n)).contains ``sorryAx
    let some r ← findDeclarationRanges? n | continue
    rows := rows.push <| Json.mkObj [("name",toString (privateToUserName n)),("line",r.range.pos.line),("column",r.range.pos.column),
      ("last",r.range.endPos.line),("open",open_),("unclear",info.type.hasSorry),
      ("texts",toJson (← liftTermElabM (texts info.type))),("doc",toJson (← findDocString? env n))]
  let states := env.constants.map₂.toList.filterMap fun (n,_) => match n with
    | .str spec "State" => if env.contains (spec ++ `spec) then some (toString n,toJson (getStructureFields env n)) else none
    | _ => none
  let words := words.map fun (n,xs) => (toString n,toJson (xs.map (·.getString!)))
  logInfo m!"hence-names {(Json.mkObj (words ++ states)).compress}"
  logInfo m!"hence-definitions {(Json.mkObj own.toList).compress}"
  logInfo m!"hence-theorems {(Json.arr rows).compress}"
  writeModule env out.getString

end Hence.Core.Theory
