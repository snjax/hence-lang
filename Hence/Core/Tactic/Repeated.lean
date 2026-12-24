import Hence.Core.Tactic.Close

/-!
Searches that ran twice.

The code of a method can search for the greatest solution of the same condition twice, for instance if it computes a
level before and after a fee and the fee is zero on this path. Each search leaves a number and says that no solution
is greater. The tests between them speak about one number and the specification may name the other, so the path has
to know that they are equal.
-/
namespace Hence.Core.Tactic
open Lean Meta

/-- Learns `x = y` for every two numbers that are the greatest solution of the same condition. -/
def unify (g : MVarId) : M (Option MVarId) := g.withContext do
  let mut tops : Array (Expr × Expr × Expr) := #[]
  for (p,h) in (← get).raw do
    unless p.isAppOfArity ``Math.Top 2 do continue
    let r ← normalize p
    let_expr Math.Top P x := r.expr | continue
    if tops.any fun (P',x',_) => P' == P && x' == x then continue
    tops := tops.push (P,x,← r.mkCast h)
  let solution (P x : Expr) : M (Option Expr) := do
    let m ← mkFreshExprSyntheticOpaqueMVar (P.beta #[x])
    if ← quickly (return (← solve m.mvarId! 1).isNone) then return some (← instantiateMVars m) else return none
  let mut g := g
  let mut changed := false
  for h : i in [0:tops.size] do
    let (P,x,hx) := tops[i]
    let some (_,y,hy) := (tops.extract 0 i).find? (·.1 == P) | continue
    let some p ← Verify.stage "the same search" <| solution P x | continue
    let some q ← Verify.stage "the same search" <| solution P y | continue
    let some g' ← g.withContext <| learn g (mkNatEq x y) (← mkAppM ``Math.Top.same #[hx,hy,p,q]) | return none
    g := g'
    changed := true
  if changed then settle g else return some g

end Hence.Core.Tactic
