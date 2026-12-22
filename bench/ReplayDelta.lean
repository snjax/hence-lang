import Lean.Environment
import Lean.Util.FoldConsts
import Lean.Data.Json

/- Compare the local inputs of successful leanchecker runs. This observer never imports
   the generated modules. Equality here deliberately says nothing about external imports. -/
open Lean

def modules := ["Certificate", "Expected", "Request"]

abbrev Inputs := NameMap (String × ConstantInfo)

def readInputs (dir : System.FilePath) : IO Inputs := do
  let mut inputs : Inputs := {}
  for mod in modules do
    let file := dir / (mod ++ ".olean")
    -- leanchecker takes constants from the most private part.
    let mut files := #[file]
    for level in [OLeanLevel.server, OLeanLevel.private] do
      let part := level.adjustFileName file
      if !(← part.pathExists) then break
      files := files.push part
    let data ← readModuleDataParts files
    let some (last, _) := data.back? | throw <| IO.userError s!"empty object {file}"
    unless last.constNames == last.constants.map (·.name) do
      throw <| IO.userError s!"inconsistent constant names in {file}"
    for ci in last.constants do
      if inputs.contains ci.name then throw <| IO.userError s!"duplicate generated constant {ci.name}"
      inputs := inputs.insert ci.name (mod, ci)
  unless (inputs.find? `Hence.Request.delivered).any (fun (m, ci) => m == "Request" && ci.isTheorem) do
    throw <| IO.userError "expected the delivery theorem in Request"
  return inputs

/-- Propagate through types and proof bodies, including intermediate definitions and
    native assumptions. A textually unchanged theorem can still depend on a new fee. -/
def affected (base current : Inputs) : NameSet := Id.run do
  let mut users : NameMap (List Name) := {}
  let mut todo := []
  for (name, entry) in base do
    if current.find? name != some entry then todo := name :: todo
  for (name, (_, ci)) in current do
    if !base.contains name then todo := name :: todo
    for dep in ci.getUsedConstantsAsSet do
      if current.contains dep || base.contains dep then
        users := users.insert dep (name :: (users.find? dep).getD [])
  let mut seen : NameSet := {}
  while let name :: rest := todo do
    todo := rest
    unless seen.contains name do
      seen := seen.insert name
      todo := (users.find? name).getD [] ++ todo
  return seen

def counts (base current : Inputs) : Json := Id.run do
  let impacted := affected base current
  let mut result := []
  for mod in modules do
    let mut added := 0
    let mut changed := 0
    let mut dependent := 0
    let mut same := 0
    let mut removed := 0
    for (name, (owner, ci)) in current do
      if owner != mod || !ci.isTheorem then continue
      match base.find? name with
      | some (prev, old) =>
        if prev != mod || !old.isTheorem then added := added + 1
        else if old != ci then changed := changed + 1
        else if impacted.contains name then dependent := dependent + 1
        else same := same + 1
      | none => added := added + 1
    for (name, (owner, ci)) in base do
      if owner == mod && ci.isTheorem &&
          !(current.find? name).any (fun (m, now) => m == mod && now.isTheorem) then
        removed := removed + 1
    result := (mod, Json.mkObj [("total", toJson (added + changed + dependent + same)),
      ("added", toJson added), ("changed", toJson changed), ("dependency_changed", toJson dependent),
      ("local_unchanged", toJson same), ("removed", toJson removed)]) :: result
  return Json.mkObj result

def main (args : List String) : IO Unit := do
  let first :: rest := args | throw <| IO.userError "expected at least one replay directory"
  let base ← readInputs ⟨first⟩
  IO.println (counts base base).compress
  for dir in rest do IO.println (counts base (← readInputs ⟨dir⟩)).compress
