import Lean.Elab.SyntheticMVars
import Lean.Meta.AppBuilder

namespace FormalEVM.IR.Auto.Inference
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

end FormalEVM.IR.Auto.Inference
