import Hence.Core.Tactic.Refute

/-!
The facts of a path in normal form, once for all of its goals.

A path of the code states each operation. Every goal on that path needs the same consequences: which
operations do not wrap, what two words together are, what a test compares. Here they are derived once
and take the place of the operations in the context.
-/
namespace Hence.Core.Tactic
open Lean Meta

/-- Tests of guesses that were not taken, by their places. Before a solver starts, the code may test a
guess for its result with a long computation. Afterwards that test says nothing new: the result has a
description of its own, which is the invariant of the loop together with the first test behind it.
A test without a product, such as the limit of an amount, bounds the inputs and is never one of them.
`order` is the order in which the code computes the variables. -/
def rejected (facts : Array Expr) (goal : Expr) (order : FVarId → Nat) : Array Nat := Id.run do
  let variables (e : Expr) := (collectFVars {} e).fvarIds
  let mut defs : Std.HashMap FVarId (Array FVarId) := {}
  let mut defines : Array Nat := #[]
  for h : i in [0:facts.size] do
    if let some (.fvar v,t) := eq? facts[i] then
      unless defs.contains v || t.containsFVar v do
        defs := defs.insert v (variables t)
        defines := defines.push i
  let cone (from_ : Array FVarId) : Std.HashSet FVarId := Id.run do
    let mut seen := {}
    let mut todo := from_
    while !todo.isEmpty do
      let v := todo.back!
      todo := todo.pop
      if seen.contains v then continue
      seen := seen.insert v
      todo := todo ++ defs.getD v #[]
    return seen
  let used := cone (variables goal)
  let results := facts.filterMap fun p => if p.isAppOfArity ``Math.Top 2 then
      match p.getArg! 1 with | .fvar v => some (order v) | _ => none
    else none
  let results := results.qsort (· < ·)
  -- long conditions with what only they use, in the order of the code
  let mut long : Array (Nat × Nat × Array FVarId) := #[]
  for h : i in [0:facts.size] do
    if defines.contains i || facts[i].isAppOf ``Math.Top || isLoopLaw facts[i] then continue
    let behind := (cone (variables facts[i])).toArray
    let own := behind.filter fun v => defs.contains v && !used.contains v
    let products := product facts[i] || own.any fun v => facts.any fun p =>
      match eq? p with | some (.fvar w,t) => w == v && product t | _ => false
    if own.size > 4 && products then long := long.push (i,behind.foldl (fun m v => max m (order v)) 0,own)
  let inOrder := long.qsort fun a b => a.2.1 < b.2.1
  let mut out := #[]
  let mut exit : Option (Nat × Array FVarId) := none
  for (i,last,own) in inOrder do
    -- the solvers that had ended by then
    let ended := (results.filter (· < last)).size
    if ended = results.size then continue
    if ended > 0 then
      if exit.all (·.1 != ended) then exit := some (ended,own); continue
      if exit.any fun (_,first) => own.any first.contains then continue
    out := out.push i
  return out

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
  -- how a search found the start of a solver does not matter once the solver has ended
  let solved := all.filterMap fun (p,_) => if p.isAppOfArity ``Math.Top 2 then some (p.getArg! 0) else none
  let facts := all.filter fun (p,h,n) => n != `test && !after.any (·.2.1 == h) &&
    !(p.isAppOfArity ``Math.Octave.Inv 4 && solved.contains (p.getArg! 0))
  -- nor does the test of a guess that was not taken
  let about := (tests ++ facts.filter fun (p,_) => p.isAppOf ``Math.Top || isLoopLaw p).foldl (fun e (p,_) => mkAnd p e)
    (← instantiateMVars (← g.getType))
  let order := (← getLCtx).foldl (fun (m : Std.HashMap FVarId Nat) d => m.insert d.fvarId d.index) {}
  let stale := rejected (facts.map (·.1)) about (order.getD · 0)
  let facts := (facts.zipIdx.filter fun (_,i) => !stale.contains i).map (·.1)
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
