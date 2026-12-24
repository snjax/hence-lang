import Hence.Core.Tactic.Arith

/-! Linear conditions about all facts at once, with two kinds of facts that a linear solver cannot know:
a share of an amount is at most the amount, and a reading of a table at an index is the reading at the
number that the index is. Both are ordinary lemmas, and the solver only puts them together. -/
namespace Hence.Core.Tactic
open Lean Meta

/-- `x*y ≤ x*c` for the products among `atoms` of which a factor has a limit `c` among the facts. -/
private def shares (facts : Array (Expr × Expr)) (atoms : Array Expr) : MetaM (Array (Expr × Expr)) := do
  let limit (y : Expr) : MetaM (Option (Nat × Expr)) := do
    let mut best := none
    for (p,h) in facts do
      let some (n,h) ← (do
        if let some (a,c) := rel? p ``LE.le then if a == y then if let some n := lit? c then return some (n,h)
        if let some (a,c) := rel? p ``LT.lt then if a == y then if let some n := lit? c then
          return some (n,← mkAppM ``Nat.le_of_lt #[h])
        return none : MetaM (Option (Nat × Expr))) | continue
      if best.all fun (m,_) => n < m then best := some (n,h)
    return best
  let mut out := #[]
  for t in atoms do
    let some (x,y) := bin? t ``HMul.hMul | continue
    if let some (n,h) ← limit y then
      out := out.push (← mkExpectedTypeHint (mkApp4 (mkConst ``Nat.mul_le_mul_left) y (mkNatLit n) x h) (mkNatLE t (mkNatMul x (mkNatLit n))),
        mkNatLE t (mkNatMul x (mkNatLit n)))
    if let some (n,h) ← limit x then
      out := out.push (← mkExpectedTypeHint (mkApp4 (mkConst ``Nat.mul_le_mul_right) x (mkNatLit n) y h) (mkNatLE t (mkNatMul (mkNatLit n) y)),
        mkNatLE t (mkNatMul (mkNatLit n) y))
  return out

/-- `i = k → t i = t k` for two of the atoms, with a local variable `i` and a number `k`. -/
private def readings (atoms : Array Expr) : MetaM (Array (Expr × Expr)) := do
  let nat := mkConst ``Nat
  let mut out := #[]
  let atoms := atoms.filter fun t => (bin? t ``HMul.hMul <|> bin? t ``HDiv.hDiv <|> bin? t ``HMod.hMod).isNone && !t.isFVar
  for t in atoms do
    for i in (collectFVars {} t).fvarIds do
      unless (← i.getType).isConstOf ``Nat do continue
      let at_ := mkLambda `i .default nat (t.abstract #[.fvar i])
      for u in atoms do
        if u.containsFVar i then continue
        for k in [0:16] do
          -- a table with several keys may differ in others
          unless (at_.beta #[mkNatLit k]) == u do continue
          let e := mkNatEq (.fvar i) (mkNatLit k)
          let h ← withLocalDeclD `h e fun h => do mkLambdaFVars #[h] (← mkCongrArg at_ h)
          let p ← mkArrow e (mkNatEq t u)
          out := out.push (← mkExpectedTypeHint h p,p)
          break
  return out

/-- Asks the solvers for the goal with all facts about numbers. There is no other search after them. -/
def plainly (g : MVarId) : MetaM Bool := g.withContext do
  let goal ← instantiateMVars (← g.getType)
  let mut facts := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let p ← instantiateMVars d.type
    if numeric p then facts := facts.push (p,d.toExpr)
  let types := (facts.map (·.1)).toList ++ [goal]
  let more ← quotientFacts types
  let mut seen : ExprSet := {}
  for p in types ++ (more.map (·.2)).toList do seen := linearAtoms p seen (whole := true)
  let atoms := seen.toArray.filter (!·.hasLooseBVars)
  let own := (← shares facts atoms) ++ (← readings atoms)
  let (_,some h) ← z3? ((facts.map (·.2)) ++ own.map (·.1)).toList goal | return false
  g.assign h
  return true

end Hence.Core.Tactic
