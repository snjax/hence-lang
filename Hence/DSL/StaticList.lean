import Lean.Elab.SyntheticMVars
import Lean.Meta.AppBuilder

namespace Hence.DSL.StaticList
open Lean Meta

/-- Inspect only the list spine, keeping the original field and method expressions. -/
def elements (xs : Expr) : MetaM (Array Expr) := do
  let mut xs := xs
  let mut result := #[]
  repeat
    xs ← whnf xs
    if xs.isAppOfArity ``List.nil 1 then return result
    unless xs.isAppOfArity ``List.cons 3 do
      throwError "expected a list of statically known length, got {xs}"
    result := result.push xs.appFn!.appArg!
    xs := xs.appArg!
  return result

open Elab in
/-- Present a statically known list to structural tactics without unfolding
    endpoint bodies. The caller still proves equality to the source list. -/
elab "static_list% " table:term : term => do
  let ds ← Term.elabTerm table none
  Term.synthesizeSyntheticMVarsNoPostponing
  let ds ← instantiateMVars ds
  let ty ← whnf (← inferType ds)
  unless ty.isAppOfArity ``List 1 do throwError "expected a list"
  mkListLit ty.appArg! (← elements ds).toList

end Hence.DSL.StaticList
