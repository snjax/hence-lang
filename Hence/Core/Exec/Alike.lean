import Lean

/-!
Cases that say the same.

A certified callee answers in one case for every way through its method. For the caller two ways are often the
same: a token takes the amount from an allowance or finds that the allowance is unlimited, and answers 1 in both
cases. What follows would be proved for each of them, and three such calls make eight proofs of the same path.
So the facts that only speak about unknowns of the callee are left out, and equal cases are proved once.
-/
namespace Hence.Core.Verify
open Lean Meta

/-- What is new in `g`, without the facts that tell nothing about the unknowns of `old` or the goal: they speak only
about new unknowns that no other fact connects with them. An entry of a new table counts as a new unknown, whatever
its key is. -/
def telling (g : MVarId) (old : FVarId → Bool) : MetaM (Array FVarId) := g.withContext do
  let mut unknowns := #[]
  let mut facts := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || old d.fvarId then continue
    if ← isProp d.type then facts := facts.push (d.fvarId,← instantiateMVars d.type) else unknowns := unknowns.push d.fvarId
  let isNew := fun h => !old h
  let own (e : Expr) : Array FVarId := (collectFVars {} e).fvarIds.filter isNew
  let bare (e : Expr) : Expr := e.replace fun e => match e.getAppFn with
    | .fvar f => if e.isApp && isNew f then some (mkNatLit 0) else none
    | _ => none
  let mut linked := own (← instantiateMVars (← g.getType))
  let mut left := facts
  -- a fact counts if it speaks of something old, or of a new unknown that a fact which counts speaks of
  let mut go := true
  while go do
    let (now,later) := left.partition fun (_,t) =>
      (collectFVars {} (bare t)).fvarIds.any old || (own t).any linked.contains || (own t).isEmpty
    left := later
    go := !now.isEmpty
    for (h,t) in now do linked := linked.push h ++ own t
  -- the types of the unknowns that stay may have unknowns too
  return (← getLCtx).foldl (init := #[]) fun out d =>
    if !d.isImplementationDetail && isNew d.fvarId && linked.contains d.fvarId then out.push d.fvarId else out

/-- The same goals, those that say the same for `base` only once. `base` is the goal from which they come. -/
def alike (base : MVarId) (gs : List MVarId) : MetaM (List MVarId) := do
  if gs.length < 2 then return gs
  let old := (← base.getDecl).lctx
  let mut cases : Array (Expr × Array (MVarId × Array FVarId)) := #[]
  for g in gs do
    let kept ← telling g old.contains
    let t ← g.withContext do instantiateMVars (← mkForallFVars (kept.map .fvar) (← instantiateMVars (← g.getType)))
    match cases.findIdx? (·.1 == t) with
    | some i => cases := cases.modify i fun (t,ms) => (t,ms.push (g,kept))
    | none => cases := cases.push (t,#[(g,kept)])
  let mut out := []
  for (t,ms) in cases do
    if ms.size < 2 then out := out ++ (ms.map (·.1)).toList; continue
    -- the common goal knows only what every one of them still has
    let mut gone := #[]
    for d in old do
      if d.isImplementationDetail then continue
      unless ← ms.allM fun (g,_) => return (← g.getDecl).lctx.contains d.fvarId do gone := gone.push d.fvarId
    let one ← base.withContext do mkFreshExprSyntheticOpaqueMVar t (← base.getTag)
    let g ← one.mvarId!.tryClearMany gone
    if (← g.getDecl).lctx.any fun d => gone.contains d.fvarId then out := out ++ (ms.map (·.1)).toList; continue
    for (m,kept) in ms do m.assign (mkAppN (.mvar g) (kept.map .fvar))
    let (_,g) ← g.introNP ms[0]!.2.size
    out := out ++ [g]
  return out

end Hence.Core.Verify
