import Lean
import Hence.Core.Theory.Lives

/-!
`each_step h` for a step `h` of an imported contract: one goal for each method,
and one for each way through it that ends differently. In a goal everything that
the method says is a hypothesis of its own: the bounds of its arguments, its
conditions and the new value of each entry. The list of calls to others stands
with its requests and answers. Afterwards `omega`, `simp_all` and `grind` find
what they need, without naming any of it.

A chain of `cases` does the same and takes minutes, as each one copies all
hypotheses. Here the proof is put together in one pass.
-/
namespace Hence.Core.Theory
open Lean Meta Elab Tactic

private structure Way where
  goal : MVarId
  /-- Conditions that are opened already. -/
  drop : Array FVarId

private structure Reader where
  /-- The goal, which no hypothesis of the method occurs in. -/
  target : Lean.Expr
  /-- The state afterwards. What does not mention it, such as `a = 0 ∨ b = 0`, is not split. -/
  last : Lean.Expr
  tag : Name

private def isCalls (e : Lean.Expr) : MetaM Bool := do
  let t ← whnfR (← inferType e)
  return t.isConstOf ``Spec.Reply || (t.isAppOfArity ``List 1 && t.appArg!.isAppOf ``Spec.Asked)

/-- Opens the facts `(proof, statement)` from first to last. `seen` are the statements that are known already. -/
private partial def openFacts (r : Reader) (ways : IO.Ref (Array Way)) : List (Lean.Expr × Lean.Expr) → Array Lean.Expr → Array FVarId → MetaM Lean.Expr
  | [], _, drop => do
    let g ← mkFreshExprSyntheticOpaqueMVar r.target r.tag
    ways.modify (·.push ⟨g.mvarId!,drop⟩)
    return g
  | (h,t) :: more, seen, drop => do
    let t := t.headBeta
    let skip := openFacts r ways more seen drop
    let keep : MetaM Lean.Expr := do
      if seen.contains t || t.isTrue then return ← skip
      -- `0 < 2 ^ 256` says nothing about the call
      if !t.hasFVar then return ← skip
      withLocalDeclD (← mkFreshUserName `h) t fun x => do
        return mkApp (← mkLambdaFVars #[x] (← openFacts r ways more (seen.push t) drop)) h
    match t.getAppFnArgs with
    | (``And,#[p,q]) => openFacts r ways ((mkApp3 (.const ``And.left []) p q h,p) :: (mkApp3 (.const ``And.right []) p q h,q) :: more) seen drop
    | (``Exists,#[α,p]) =>
      let name := match p with | .lam n .. => n | _ => `x
      let body ← withLocalDeclD name α fun x => do
        let t := (mkApp p x).headBeta
        withLocalDeclD (← mkFreshUserName `h) t fun y => do mkLambdaFVars #[x,y] (← openFacts r ways ((y,t) :: more) seen (drop.push y.fvarId!))
      mkAppOptM ``Exists.elim #[α,p,r.target,h,body]
    | (``Spec.Asks,_) =>
      let some t ← unfoldDefinition? t | throwError "each_step: {t} cannot be opened"
      openFacts r ways ((h,t.headBeta) :: more) seen drop
    | (``Spec.Choice.Picks,_) => openFacts r ways ((h,(← Core.betaReduce (← whnf t))) :: more) seen drop
    | (``Or,#[p,q]) =>
      let ends ← do
        if (t.find? (· == r.last)).isSome || (t.find? (·.isConstOf ``Spec.Asks)).isSome then pure true
        else return ← keep
      unless ends do return ← keep
      let side (s : Lean.Expr) : MetaM Lean.Expr := do withLocalDeclD (← mkFreshUserName `h) s fun y => do mkLambdaFVars #[y] (← openFacts r ways ((y,s) :: more) seen (drop.push y.fvarId!))
      mkAppOptM ``Or.elim #[p,q,r.target,h,← side p,← side q]
    | _ => keep

/-- All that the hypothesis says about one method, as hypotheses of their own. `last` is the state after the call. -/
def openStep (g : MVarId) (h : FVarId) (last : Lean.Expr) : MetaM (List MVarId) := g.withContext do
  let t ← instantiateMVars (← h.getType)
  let some t ← unfoldDefinition? t | throwError "each_step: {t} is no relation of an import"
  let ways ← IO.mkRef #[]
  let e ← openFacts ⟨← instantiateMVars (← g.getType),← instantiateMVars last,← g.getTag⟩ ways [(.fvar h,t.headBeta)] #[] #[h]
  g.assign e
  (← ways.get).toList.mapM fun w => do
    let mut g ← w.goal.tryClearMany w.drop
    -- each replacement gives the other equations a new identity, so look again every time
    while true do
      let some g' ← replaceOne g | break
      g := g'
    return g
where
  replaceOne (g : MVarId) : MetaM (Option MVarId) := g.withContext do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let some (_,a,b) := (← instantiateMVars d.type).eq? | continue
      unless (a.isFVar || b.isFVar) && (← isCalls a) do continue
      if let some (some g') ← observing? (subst? g d.fvarId) then return some g'
    return none

/-- In a history of several contracts the step belongs to the model of one of them. This writes its own `Step` and `State`. -/
def readable (g : MVarId) (h : FVarId) : MetaM MVarId := g.withContext do
  let known (e : Lean.Expr) := withTransparency .instances <| whnf e
  let t ← known (← instantiateMVars (← h.getType))
  let mut g ← g.replaceLocalDeclDefEq h t
  for a in t.getAppArgs do
    if a.isFVar then
      let old ← instantiateMVars (← inferType a)
      let new ← Meta.transform old (post := fun e => do
        if e.isAppOf ``Spec.Model.State then return .done (← known e) else return .continue)
      if new != old then g ← g.replaceLocalDeclDefEq a.fvarId! new
  return g

/-- See the head of the file. -/
elab "each_step " h:ident : tactic => withMainContext do
  let g ← readable (← getMainGoal) (← getFVarId h)
  replaceMainGoal [g]
  withMainContext do
  let h ← getFVarId h
  let t ← whnfR (← instantiateMVars (← h.getType))
  let .const step _ := t.getAppFn | throwError "each_step: this is no step of an imported contract"
  let args := t.getAppArgs
  let env ← getEnv
  let some (.inductInfo info) := env.find? step | throwError "each_step: {t} is no step of an imported contract"
  let names ← info.ctors.toArray.mapM fun n => do
    forallTelescope (← getConstInfo n).type fun xs _ => return {explicit := true,varNames := ← (xs.toList.drop info.numParams).mapM fun x => x.fvarId!.getUserName : AltVarNames}
  -- A name that is written out, as in `Step a c "deposit" did b`, leaves one method.
  let written := args.filter (·.isStringLit)
  let (moved,_,g) ← g.generalizeHyp (written.map fun e => {expr := e,hName? := some `called}) #[h]
  let h := (moved.get h).fvarId!
  let mut goals := []
  for s in ← g.cases h names do
    let (other,g) ← s.mvarId.withContext do
      let mut g := s.mvarId
      for d in ← getLCtx do
        if let some (_,.lit (.strVal x),.lit (.strVal y)) := (← instantiateMVars d.type).eq? then
          if written.any (fun e => e == .lit (.strVal x) || e == .lit (.strVal y)) && d.userName.eraseMacroScopes == `called then
            if x == y then g ← g.tryClear d.fvarId
            else
              g.assign (← mkAbsurd (← g.getType) d.toExpr (← mkDecideProof (← mkAppM ``Not #[← inferType d.toExpr])))
              return (true,g)
      return (false,g)
    if other then continue
    let s := {s with mvarId := g}
    let some rel := s.fields.back? | throwError "each_step: unexpected form of {t}"
    let last := s.subst.apply args.back!
    goals := goals ++ (← openStep s.mvarId rel.fvarId! last)
  replaceMainGoal goals

end Hence.Core.Theory
