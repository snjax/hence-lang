import Hence.Core.Exec.Refuse

/-! Failures on other lines of the source.

A reason to revert names its line, and a run passes the failures of many other lines before it gets
there. That two lines differ is enough, so neither the state of such a failure nor the reason is evaluated. -/
namespace Hence.Core.Spec

/-- An end of the run whose updates all stand on other lines. -/
theorem avoids_elsewhere {n : Nat} {H : Point → Prop} {G : State → Prop} {vs : List Nat} {t : Track} {k : Commit}
    (lines : t.writes.all (fun pt => pt.line != n) = true) :
    (ended vs t k).Avoids G fun pt => n = pt.line → H pt := by
  refine avoids_ended.mpr (fails_intro fun pt m e => ?_)
  obtain ⟨w,mem,rfl⟩ := List.mem_map.mp m
  have := List.all_eq_true.mp lines w mem
  simp_all

open Lean Meta in
/-- Closes `g` if it is about an end of the run on other lines. -/
def closeElsewhere (g : MVarId) : MetaM Bool := g.withContext do
  let saved ← saveState
  try
    let [m] ← g.apply (mkConst ``avoids_elsewhere) | saved.restore; return false
    let some (_,lines,_) := (← instantiateMVars (← m.getType)).eq? | saved.restore; return false
    if (← whnfD lines).isConstOf ``Bool.true then
      m.assign (← mkEqRefl (mkConst ``Bool.true))
      return true
  catch e => if e.isInterrupt then throw e
  saved.restore
  return false

/-- With this the simplifier drops all that comes after the last failure on the line of the reason. -/
simproc_decl end_elsewhere (Trace.Avoids _ _ (ended _ _ _)) := fun e => do
  let m ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar e
  unless ← closeElsewhere m.mvarId! do return .continue
  return .done {expr := Lean.mkConst ``True, proof? := some (← Lean.Meta.mkEqTrue (← Lean.instantiateMVars m))}

end Hence.Core.Spec
