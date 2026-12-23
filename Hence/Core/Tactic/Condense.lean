import Hence.Core.Tactic.Refute

/-!
The facts of a path in normal form, once for all of its goals.

A path of the code states each operation. Every goal on that path needs the same consequences: which
operations do not wrap, what two words together are, what a test compares. Here they are derived once
and take the place of the operations in the context.
-/
namespace Hence.Core.Tactic
open Lean Meta

/-- Puts the normal form of the context in place of the facts for which `skip` is false. A fact with
the name `test` keeps it, and what the context says after the last of them about numbers without a
definition stays behind it. The result is `none` if the facts contradict each other. -/
def condense (g : MVarId) (skip : Expr → Bool) : MetaM (Option MVarId) :=
  withOptions (exponentiation.threshold.set · 4096) <| g.withContext do
  let mut all : Array (Expr × Expr × Name) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless ← isProp d.type do continue
    let t ← instantiateMVars d.type
    unless skip t do all := all.push (t,d.toExpr,d.userName.eraseMacroScopes)
  let mut defined : FVarIdSet := {}
  for (p,_) in all do if let some (.fvar v,_) := eq? p then defined := defined.insert v
  let variables (e : Expr) := (collectFVars {} e).fvarIds
  let place := (all.zipIdx.filter fun ((_,_,n),_) => n == `test).back?.elim all.size (·.2)
  let tests := all.filter (·.2.2 == `test)
  let after := (all.extract place all.size).filter fun (p,_,n) => n != `test && !(variables p).any defined.contains
  let facts := all.filter fun (_,h,n) => n != `test && !after.any (·.2.1 == h)
  let run : M (Option MVarId) := do
    let hyps := (facts ++ after).map fun (p,h,_) => (p,h)
    let p ← Refute.setup (hyps.map (·.1)) (mkConst ``False)
    unless p.loose do modify ({· with problem := some p, models := p.raised (p.models 6 200)})
    let some g ← Verify.stage "condense: learn" <| learnAll g hyps | return none
    let some g ← Verify.stage "condense: settle" <| settle g | return none
    g.withContext do
    let s ← get
    let mut new : Array (Name × Expr × Expr) := #[]
    for (p,h) in s.raw do
      let r ← normalize p
      new := new.push (`found,r.expr,← r.mkCast h)
    for (p,h,_) in tests do
      let r ← normalize p
      if r.expr.isConstOf ``False then
        g.assign (← mkFalseElim (← g.getType) (← r.mkCast h))
        return none
      new := new.push (`test,r.expr,← r.mkCast h)
    for (p,h,n) in after do new := new.push (n,p,h)
    -- a definition is written out everywhere but in the goal
    let mut known : FVarIdMap (FVarId × Expr) := {}
    for (p,h,_) in facts do if let some (.fvar v,t) := eq? p then unless known.contains v do known := known.insert v (h.fvarId!,t)
    let mut stay : FVarIdSet := {}
    let mut todo := (variables (← instantiateMVars (← g.getType))) ++ new.flatMap fun (_,p,_) => variables p
    let mut seen : FVarIdSet := {}
    while !todo.isEmpty do
      let v := todo.back!
      todo := todo.pop
      if seen.contains v then continue
      seen := seen.insert v
      match s.eqs.find? (·.1 == .fvar v), known.get? v with
      | some (_,t,.fvar h), _ => stay := stay.insert h; todo := todo ++ variables t
      | _, some (h,t) => stay := stay.insert h; todo := todo ++ variables t
      | _, none => pure ()
    let old := (all.map (·.2.1.fvarId!)) ++ s.eqs.filterMap (·.2.2.fvarId?)
    let mut g := g
    for (n,p,h) in new do g := (← (← g.assert n p h).intro1P).2
    return some (← g.tryClearMany (old.filter (!stay.contains ·)))
  run.run' {}

end Hence.Core.Tactic
