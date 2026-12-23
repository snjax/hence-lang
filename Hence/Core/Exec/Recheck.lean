import Lean

/-! For debugging the prover. A step can be easy to find and still hard for the
kernel, mostly when it has to unfold a number of 256 bits. `culprit` finds the
smallest part of a proof that is slow on its own. -/
namespace Hence.Core.Verify
open Lean Meta

/-- Heartbeats, in thousands, after which a part counts as slow. -/
private def patience : Nat := 4000

/-- The kernel accepts this proof quickly in its context. -/
def quick (e : Expr) : MetaM Bool := do
  let type ← instantiateMVars (← inferType e)
  let xs := (← getLCtx).getFVars
  let value ← mkLambdaFVars xs e
  let type ← mkForallFVars xs type
  if value.hasMVar || type.hasMVar then return true
  let env ← getEnv
  let check : MetaM Bool := do
    -- the kernel reads its limit from the options
    withCurrHeartbeats <| withOptions (fun o => maxHeartbeats.set (Elab.async.set o false) patience) <|
      addDecl (.thmDecl {name := ← mkFreshUserName `step, levelParams := [], type, value})
    return true
  let ok ← tryCatchRuntimeEx check fun _ => return false
  setEnv env
  return ok

/-- `none` if everything is quick. -/
partial def culprit (e : Expr) : MetaM (Option MessageData) := do
  if ← quick e then return none
  match e with
  | .lam .. => lambdaBoundedTelescope e 1 fun _ b => below e b
  | .letE n t v b _ =>
    if let some r ← culprit v then return some r
    withLetDecl n t v fun x => below e (b.instantiate1 x)
  | .mdata _ b => below e b
  | _ =>
    let f := e.getAppFn
    if f.isLambda then
      if let some r ← culprit f then return some r
    for a in e.getAppArgs do
      if ← isProof a then
        if let some r ← culprit a then return some r
    some <$> report e
where
  below (e b : Expr) : MetaM (Option MessageData) := do
    if let some r ← culprit b then return some r
    some <$> report e
  report (e : Expr) : MetaM MessageData := do
    let g ← mkFreshExprMVar (← inferType e)
    -- arguments that are proofs are fine, so only their statements matter
    let args ← e.getAppArgs.mapM fun a => do
      if ← isProof a then pure m!"\n  proof of {← inferType a}" else pure m!"\n  {a}"
    addMessageContextFull m!"{← ppGoal g.mvarId!}\nby {e.getAppFn}{MessageData.joinSep args.toList ""}"

end Hence.Core.Verify
