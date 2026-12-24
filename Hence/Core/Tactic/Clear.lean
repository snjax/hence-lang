import Hence.Core.Tactic.Ordered

/-! Contexts with many facts.

A path of a large method has hundreds of facts, and every search chooses the ones it needs. Lean drops facts one
after the other and looks through the whole context for each, so the choice cost more than most of the searches. -/
namespace Hence.Core.Tactic
open Lean Meta

/-- Whether a hypothesis is a fact and not a number. The usual facts show it by their head. -/
def isFact (t : Expr) : MetaM Bool :=
  match t.getAppFn with
  | .const n _ =>
    if n == ``Eq || n == ``LT.lt || n == ``LE.le || n == ``Not || n == ``And || n == ``Or then return true
    else if n == ``Nat then return false
    else isProp t
  | _ => isProp t

/-- Drops all of `hs` in one step. What the goal or a hypothesis that stays speaks about stays too. -/
def clearAll (g : MVarId) (hs : Array FVarId) : MetaM MVarId := g.withContext do
  if hs.isEmpty then return g
  let decl ← g.getDecl
  let target ← instantiateMVars decl.type
  let mut gone : Ordered.Set FVarId := hs.foldl (·.insert ·) {}
  let mut open_ := target.hasMVar
  let keep (gone : Ordered.Set FVarId) (e : Expr) : Ordered.Set FVarId :=
    if e.hasAnyFVar gone.contains then (collectFVars {} e).fvarIds.foldl (·.erase ·) gone else gone
  gone := keep gone target
  -- a hypothesis speaks about earlier ones only
  for d in decl.lctx.decls.toArray.reverse do
    let some d := d | continue
    if gone.contains d.fvarId then continue
    for e in d.type :: (d.value? (allowNondep := true)).toList do
      let e ← instantiateMVars e
      open_ := open_ || e.hasMVar
      gone := keep gone e
  -- the context of an open goal inside may speak about any of them
  if open_ then return ← g.tryClearMany hs
  if gone.isEmpty then return g
  let lctx := hs.foldl (fun lctx h => if gone.contains h then lctx.erase h else lctx) decl.lctx
  let new ← mkFreshExprMVarAt lctx (decl.localInstances.filter fun i => !gone.contains i.fvar.fvarId!) target .syntheticOpaque decl.userName
  g.assign new
  return new.mvarId!

end Hence.Core.Tactic
