import FormalEVM.DSL.Fixed.Protocol
import Lean.Elab.Tactic.ElabTerm

namespace FormalEVM.DSL.Fixed
open Lean Meta Elab

/-- Omitted event catalogues are empty. Eventful replay then rejects
    any reachable LOG without a matching declaration. -/
elab "declared_events " ns:ident : term => do
  let name := ns.getId ++ `events
  if (← getEnv).contains name then
    return mkConst name
  mkListLit (mkConst ``DSL.Fixed.Event) []

elab "declared_errors " ns:ident : term => do
  let name := ns.getId ++ `errors
  if (← getEnv).contains name then return mkConst name
  mkListLit (mkConst ``DSL.Fixed.ErrorDecl) []

/-- Reduce just the named predicate, without executing any user tactic.
An omitted condition is True. An ill-typed declaration is an error. -/
elab "declared_invariant " ns:ident : term => do
  let name := ns.getId ++ `invariant
  match (← getEnv).find? name with
  | none => return mkLambda `s .default (mkConst (ns.getId ++ `State)) (mkConst ``True)
  | some (.defnInfo info) =>
    unless info.levelParams.isEmpty do throwError "expected a monomorphic invariant"
    return info.value
  | some _ => throwError "expected an invariant definition"

end FormalEVM.DSL.Fixed
