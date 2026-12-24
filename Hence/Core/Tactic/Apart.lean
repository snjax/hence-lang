import Hence.Core.Tactic.Optima

/-! Questions about an optimum with a choice inside that does not depend on the unknown.

An amplification that moves between two moments is a number with two conditions, and it stands in the
condition of the optimum several times. That the optimum exists needs only that this number is positive.
So each such choice becomes a variable, with this one fact if it can be proved, and the conditions inside
never meet those of the question itself. -/
namespace Hence.Core.Tactic.Optima
open Lean Meta

/-- The largest choices between numbers that do not mention the unknown. -/
private partial def choices (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  if e.isAppOfArity ``ite 5 && !e.hasLooseBVars && (e.getArg! 0).isConstOf ``Nat then
    if acc.contains e then acc else acc.push e
  else match e with
    | .app f a => choices a (choices f acc)
    | .lam _ _ b _ => choices b acc
    | .mdata _ a => choices a acc
    | _ => acc

/-- Proves that an optimum exists for any numbers in the place of its choices. `t` is the question. -/
def apart (g : MVarId) (t P : Expr) (attempt : MVarId → M Bool) : M Bool := g.withContext do
  let cs := choices P
  if cs.isEmpty then return false
  let mut args := #[]
  let mut known := #[]
  for c in cs do
    let p := mkNatLE (mkNatLit 1) c
    let m ← mkFreshExprSyntheticOpaqueMVar p
    let ok ← attempt m.mvarId!
    known := known.push ok
    args := args.push c
    if ok then args := args.push (← instantiateMVars m)
  let general ← withLocalDeclsDND (cs.map fun _ => (`choice,mkConst ``Nat)) fun vs => do
    let t := t.replace fun e => (cs.findIdx? (· == e)).map (vs[·]!)
    let mut out := t
    for i in (List.range vs.size).reverse do
      if known[i]! then out ← mkArrow (mkNatLE (mkNatLit 1) vs[i]!) out
      out ← mkForallFVars #[vs[i]!] out
    return out
  let m ← mkFreshExprSyntheticOpaqueMVar general
  unless ← attempt m.mvarId! do return false
  g.assign (mkAppN (← instantiateMVars m) args)
  return true

end Hence.Core.Tactic.Optima
