import Hence.Core.Tactic.Solver

/-!
A finished part of a long proof becomes a theorem of its own.

The proof of a path is a nest of steps, and closing the variables of one step copies every shared term
once for each depth at which it occurs. With hundreds of facts and dozens of goals on one path these
copies take more memory than the search. A theorem of its own is closed once, and what stays in the
nest is its name with the variables and facts that it uses.
-/
namespace Hence.Core.Tactic.Seal
open Lean Meta

/-- Proofs with fewer objects stay where they are. -/
private def small : Nat := 2000

/-- A hash of the numbers in `e`. The hash of an expression sees only their low 64 bits, which are zero
in every selector and every short text at the start of a word. -/
private def numbers (e : Expr) : MetaM UInt64 := do
  let seen ← IO.mkRef (7 : UInt64)
  e.forEach fun
    | .lit (.natVal n) => unless n < 2^64 do seen.modify (mixHash · (hash (toString n)))
    | _ => pure ()
  seen.get

/-- The proof `e` of `type` as an application of a new theorem. It stays as it is if it is small or
open, or has a definition among its variables. A `sorry` is never put under another name. -/
def sealed (e type : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  let type ← instantiateMVars type
  if e.hasMVar || type.hasMVar || e.hasSorry || type.hasSorry then return e
  if (← e.numObjs) < small then return e
  let (_,used) ← (e.collectFVars *> type.collectFVars).run {}
  let (_,_,xs) ← removeUnused (← getLCtx).getFVars used
  if ← xs.anyM fun x => return (← x.fvarId!.getDecl).isLet then return e
  let statement ← mkForallFVars xs type
  let value := ShareCommon.shareCommon' (← mkLambdaFVars xs e)
  if statement.hasFVar || value.hasFVar then return e
  -- two paths may contain the same part, and inside a theorem Lean accepts only names under its own
  let name := (← getEnv).asyncPrefix?.getD `Hence.Core ++ `_part ++ .mkSimple s!"p{hash statement}_{← numbers statement}_{hash value}"
  match (← getEnv).find? name with
  | some info => unless info.type == statement do return e
  | none =>
    Solver.restore value
    withOptions (Elab.async.set · false) <|
      addDecl (.thmDecl {name, levelParams := [], type := statement, value})
  return mkAppN (mkConst name) xs

/-- Runs `run` on the goal and gives it a theorem of its own. -/
def part {m : Type → Type} [Monad m] [MonadLiftT MetaM m] (goal : MVarId) (run : MVarId → m Unit) : m Unit := do
  let type ← goal.getType
  let g ← (goal.withContext do mkFreshExprSyntheticOpaqueMVar type (← goal.getTag) : MetaM Expr)
  run g.mvarId!
  (goal.withContext do goal.assign (← sealed g type) : MetaM Unit)

end Hence.Core.Tactic.Seal
