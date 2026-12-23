import Hence.Core.Tactic.Pairs
import Hence.Core.Tactic.Summary

/-! Conditions of the loop for a long division, see `Math.Division`. -/
namespace Hence.Core.Tactic
open Lean Meta Math

/-- Proves the goals in turn. Facts from their contexts do not stay. -/
def solveAll (gs : List MVarId) (splits : Nat) : M (Option Open) := do
  let s ← get
  for g in gs do
    set s
    unless ← g.isAssigned do
      if let some o ← solve g splits then return some o
  set s
  return none

/-- The divisions that are over give the quotient and the remainder. -/
def divisionExits (g : MVarId) : M (Option MVarId) := do
  let mut g := g
  for (p,h) in (← get).raw do
    if p.isAppOfArity ``Division.Inv 4 then
      let next ← g.withContext do
        let m ← mkFreshExprSyntheticOpaqueMVar (mkNatLT (p.getArg! 3) (p.getArg! 1))
        unless ← quickly (return (← solve m.mvarId! 0).isNone) do return some g
        let pf ← mkAppM ``Division.exit #[h,← instantiateMVars m]
        learn g (← inferType pf) pf
      let some g' := next | return none
      g := g'
  return some g

/-- The first arrival. `n` words of the dividend allow `n+1` rounds. -/
def divisionStart (g : MVarId) (splits : Nat) : M (Option Open) := do
  let t ← instantiateMVars (← g.getType)
  let some (_,n) := rel? t ``LE.le | return some ⟨g,"rounds"⟩
  let some n := lit? n | return some ⟨g,"rounds"⟩
  unless n ≥ 2 do return some ⟨g,"a division needs two rounds"⟩
  let (b,r,pos) := (← mkFreshExprMVar (mkConst ``Nat),← mkFreshExprMVar (mkConst ``Nat),← mkDecideProof (mkNatLT (mkNatLit 0) (mkNatLit (n-1))))
  let big ← mkFreshExprSyntheticOpaqueMVar (mkNatLT (mkNatLit 0) b)
  let small ← mkFreshExprSyntheticOpaqueMVar (mkNatLT r (mkNatMul (mkNatPow (mkNatLit 2) (mkNatLit (253*(n-1)))) b))
  let rule := mkAppN (mkConst ``Division.left_le) #[b,r,mkNatLit (n-1),big,pos,small]
  unless ← isDefEq (← inferType rule) t do return some ⟨g,"rounds"⟩
  g.assign rule
  solveAll [big.mvarId!,small.mvarId!] splits

end Hence.Core.Tactic
