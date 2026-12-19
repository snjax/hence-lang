import Hence.DSL.Fixed.Domain

namespace Hence.DSL.Fixed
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
  -- The compiler also accepts the expanded form (separate init and
  -- methods definitions). Recheck these roots even if no invariant exists.
  for field in [`init, `methods] do
    let entry := ns.getId ++ field
    if (← getEnv).contains entry then checkExecution (mkConst entry)
  let name := ns.getId ++ `invariant
  match (← getEnv).find? name with
  | none => return mkLambda `s .default (mkConst (ns.getId ++ `State)) (mkConst ``True)
  | some (.defnInfo info) =>
    unless info.levelParams.isEmpty do throwError "expected a monomorphic invariant"
    -- Handwritten declarations must also satisfy the DSL boundary. Do
    -- not append new assumptions here: replay must see the original predicate.
    lambdaTelescope info.value fun _ body => do
      let guards ← arithmeticDomains body
      for guard in guards do
        let mut rest := body.consumeMData
        while rest.isAppOfArity ``And 2 && rest.appFn!.appArg! != guard do
          rest := rest.appArg!.consumeMData
        unless rest.isAppOfArity ``And 2 do
          throwError "missing UInt domain obligation, declare the state condition with invariant"
    return info.value
  | some _ => throwError "expected an invariant definition"

end Hence.DSL.Fixed
