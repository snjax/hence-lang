import Lean

/-! One word, one name. -/
namespace Hence.Core.Verify
open Lean Meta

/-- The simplifier computes the numbers in types, so one address can appear both as `Fin.val (n := 2^160) a`
and with the digits of `2^160`. Terms are compared by their form, and the two would become unknowns that have
nothing to do with each other. Every fact and the goal get the first spelling among the terms `found`, which
come back without repetitions. -/
def oneSpelling (g : MVarId) (found : Array Expr) : MetaM (MVarId × Array Expr) := do
  let mut first : Array Expr := #[]
  let mut other : Array (Expr × Expr) := #[]
  for e in found do
    unless e.isAppOfArity ``Fin.val 2 do continue
    match first.find? (·.appArg! == e.appArg!) with
    | some e' => other := other.push (e,e')
    | none => first := first.push e
  if other.isEmpty then return (g,found)
  let sub (e : Expr) : Expr := e.replace fun t => (other.find? (·.1 == t)).map (·.2)
  let mut g := g
  for d in (← g.getDecl).lctx do
    if d.isImplementationDetail then continue
    let t ← g.withContext <| instantiateMVars d.type
    g ← g.replaceLocalDeclDefEq d.fvarId (sub t)
  g ← g.replaceTargetDefEq (sub (← instantiateMVars (← g.getType)))
  return (g,found.foldl (fun out e => let e := sub e; if out.contains e then out else out.push e) #[])

end Hence.Core.Verify
