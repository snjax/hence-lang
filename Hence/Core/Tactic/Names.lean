import Hence.Core.Tactic.Clear

/-!
Names for the numbers of a path.

The words of the machine, the arguments and the answers of a path become variables. One after the other, every name
took all facts about it out of the context, compared each term in them with the new name's, checked the types of all of
them, and put them back. A path has hundreds of names and facts. This does it once for all of them.
-/
namespace Hence.Core.Tactic
open Lean Meta

/-- Gives numbers names of their own, in this order: an earlier term may contain a later one. Each fact comes after the
last name that it mentions, as if the names came one by one, since a definition follows what it is made of. `none` if
the facts depend on each other, or if the result has no type. -/
def nameAll (g : MVarId) (names : Array (Expr × Name)) : MetaM (Option MVarId) := g.withContext do
  -- two spellings of one number share the first name, and a term that has lost a part to an earlier name has gone
  let mut place : ExprMap Nat := {}
  let mut plain : Array (Expr × Nat) := #[]
  let mut numbered : ExprMap Nat := {}
  for (e,_) in names, i in [0:names.size] do
    if place.contains e then continue
    if (e.find? fun x => x != e && place.contains x).isSome then continue
    let number := (e.getAppArgs.back?.bind (·.nat?)).map fun n => mkApp e.appFn! (mkRawNatLit n)
    let known : Option Nat ← match number with
      | some key => pure (numbered.get? key)
      | none => do
        let same ← plain.findM? fun (x,_) => withReducibleAndInstances (isDefEq x e)
        pure (same.map (·.2))
    if number.isNone && known.isNone then plain := plain.push (e,i)
    if let some key := number then unless known.isSome do numbered := numbered.insert key i
    place := place.insert e (known.getD i)
  -- the facts with the places of the names in them, the last one first
  let mut facts : Array (LocalDecl × Expr × List Nat) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    unless t.hasFVar do continue
    unless ← isFact t do continue
    let is := (inside place t #[]).qsort (· > ·)
    unless is.isEmpty do facts := facts.push (d,t,is.toList)
  let taken : VarSet := facts.foldl (init := {}) fun m (d,_) => m.insert d.fvarId
  let target ← instantiateMVars (← g.getType)
  -- `hasAnyFVar` forgets what it has seen, and the memory of a path shares almost all of its parts
  let bound (e : Expr) := (e.find? fun x => x.isFVar && taken.contains x.fvarId!).isSome
  if bound target then return none
  for d in ← getLCtx do
    if bound (← instantiateMVars d.type) || (← d.value?.mapM instantiateMVars).any bound then return none
  let order := (facts.zipIdx.qsort fun (a,i) (b,j) => decide (a.2.2 < b.2.2) || a.2.2 == b.2.2 && i < j).map (·.1)
  let rec enter (i k : Nat) (xs all args : Array Expr) (fuel : Nat) : MetaM (Expr × Array Expr) := do
    let rename (e : Expr) := e.replace fun x => (place.get? x).map (xs[·]!)
    match fuel with
    | 0 => throwError "names"
    | fuel+1 =>
      -- the facts whose last name is there
      if let some (d,t,is) := order[k]? then
        if is.headD 0 < i then
          return ← withLocalDecl d.userName d.binderInfo (rename t) fun h =>
            enter i (k+1) xs (all.push h) (args.push d.toExpr) fuel
      if let some (e,name) := names[i]? then
        return ← withLocalDeclD name (← inferType e) fun x => enter (i+1) k (xs.push x) (all.push x) (args.push e) fuel
      return (← mkForallFVars all (rename target),args)
  let (type,args) ← enter 0 0 #[] #[] #[] (names.size+facts.size+1)
  unless ← isTypeCorrect type do return none
  let left := facts.foldl (init := ← getLCtx) fun ctx (d,_) => ctx.erase d.fvarId
  let new ← withLCtx left (← getLocalInstances) <| mkFreshExprSyntheticOpaqueMVar type (← g.getTag)
  g.assign (mkAppN new args)
  return (← new.mvarId!.introNP args.size).2
where
  /-- The places of the names in a term. What a name stands for is not looked into. -/
  inside (place : ExprMap Nat) (t : Expr) (acc : Array Nat) : Array Nat :=
    (go place t).run (acc,{}) |>.2.1
  go (place : ExprMap Nat) (e : Expr) : StateM (Array Nat × ExprSet) Unit := do
    unless e.hasFVar do return
    if (← get).2.contains e then return
    modify fun (a,s) => (a,s.insert e)
    if let some i := place.get? e then
      modify fun (a,s) => (if a.contains i then a else a.push i,s)
    else match e with
      | .app f a => go place f; go place a
      | .lam _ a b _ | .forallE _ a b _ => go place a; go place b
      | .letE _ t v b _ => go place t; go place v; go place b
      | .mdata _ a | .proj _ _ a => go place a
      | _ => return

end Hence.Core.Tactic
