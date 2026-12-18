import FormalEVM.DSL.Syntax
import FormalEVM.DSL.Callback

namespace FormalEVM.DSL.CallbackSyntax
open Lean
open scoped FormalEVM.DSL.Syntax

scoped syntax "callback" ident "(" fArg,* ")" "{" fRule* "return" fExp "}" : fItem
scoped syntax "require" "call" ident "(" fExp,* ")" "during" ident : fRule
scoped syntax "phased" "contract" ident "{" fItem* "}" : command

private def binder (path : Ident) : MacroM (Name × Name) := do
  let n := path.getId
  unless !n.isAtomic && n.getPrefix.isAtomic do
    Macro.throwErrorAt path "expected phase.method"
  return (n.getPrefix, Name.mkSimple n.getString!)

/-- Callback declarations participate in the contract ABI, but are not
    available outside their phase. Keep the declared table independent of
    call sites so the checker can reject dangling or repeated openings. -/
macro_rules
  | `(phased contract $id:ident { $items:fItem* }) => do
    let mut declarations : List (Name × Name) := []
    let mut entries : Array Term := #[]
    for item in items do
      if let `(fItem| callback $path:ident($_,*) { $_:fRule* return $_:fExp }) := item then
        let (phase,name) ← binder path
        if declarations.any (fun (p,n) => p == phase || n == name) then
          Macro.throwErrorAt path "duplicate callback or phase"
        declarations := (phase,name) :: declarations
        entries := entries.push (← `(Callback.Window.mk $(quote name.toString) $(quote phase.toString)))
    if declarations.isEmpty then Macro.throwErrorAt id "expected a callback declaration"
    let mut expanded : Array (TSyntax `fItem) := #[]
    let mut used : List Name := []
    for item in items do
      match item with
      | `(fItem| callback $path:ident($args,*) { $xs:fRule* return $v:fExp }) =>
        let (_,name) ← binder path
        let method := mkIdentFrom path name
        expanded := expanded.push (← `(fItem| external $method:ident($args,*) { $xs* return $v }))
      | `(fItem| external $method:ident($args,*) { $xs:fRule* $[return $v:fExp]? }) =>
        let mut rules := #[]
        for r in xs do
          if let `(fRule| require call $callee:ident($params,*) during $phase:ident) := r then
            let some name := declarations.lookup phase.getId
              | Macro.throwErrorAt phase "no callback declared for this phase"
            if used.contains phase.getId then Macro.throwErrorAt phase "phase already opened"
            used := phase.getId :: used
            let cb := mkIdentFrom phase name
            rules := rules.push (← `(fRule| require call $callee:ident($params,*)
              callback [$cb:ident] during $phase:ident))
          else rules := rules.push r
        expanded := expanded.push (← `(fItem| external $method:ident($args,*) { $rules* $[return $v]? }))
      | _ => expanded := expanded.push item
    unless used.length == declarations.length do Macro.throwErrorAt id "unused callback declaration"
    let key := mkIdentFrom id (id.getId ++ `windows)
    let table ← `(def $key:ident : List Callback.Window := [$entries,*])
    let c ← `(contract $id:ident { $expanded* })
    return mkNullNode #[table.raw,c.raw]

end FormalEVM.DSL.CallbackSyntax
