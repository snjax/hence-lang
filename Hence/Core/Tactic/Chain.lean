import Hence.Core.Tactic.Model
import Lean.Elab.Tactic.Omega

/-! Equations on which `omega` would never stop.

If no coefficient of an equation is 1 or -1, `omega` divides it by the smallest one and names the rest. The new
unknown is a term with all unknowns before it, and going through such terms takes twice as long after each division.
`3*x = 2^32*y` needs 16 divisions and more than a minute, and a sum modulo 2^256 next to a product by 3 needs 127. The
heartbeats do not stop it. So the divisions are counted here first, on the coefficients alone. -/
namespace Hence.Core.Tactic
open Lean Meta Elab.Tactic

/-- An equation `Σ cᵢ xᵢ + k = 0` by its coefficients and `k`. -/
abbrev Equation := List Int × Int

private def Equation.minus (e : Equation) (c : Int) (d : Equation) : Equation :=
  ((List.range (max e.1.length d.1.length)).map fun i => e.1.getD i 0 - c * d.1.getD i 0,e.2 - c * d.2)

/-- How many divisions `omega` needs to solve the equations, counted up to `limit`. -/
partial def divisions (limit : Nat) (equations : List Equation) (count := 0) : Nat := Id.run do
  if limit ≤ count then return count
  let mut rows : List Equation := []
  let mut best : Option (Nat × Nat × Equation) := none
  for (cs,k) in equations do
    let g := cs.foldl (fun g c => g.gcd c.natAbs) 0
    if g = 0 then continue
    -- no solution, so it stops here
    if k % g ≠ 0 then return count
    let row : Equation := (cs.map (· / g),k / g)
    rows := row :: rows
    for (c,i) in row.1.zipIdx do
      if c ≠ 0 && best.all (c.natAbs < ·.1) then best := some (c.natAbs,i,row)
  let some (least,i,row) := best | return count
  let solve := fun (row : Equation) (rows : List Equation) =>
    let c := row.1.getD i 0
    rows.map fun r => r.minus (r.1.getD i 0 * c) row
  if least = 1 then return divisions limit (solve row rows) count
  let m := least + 1
  let fresh := (rows.map (·.1.length)).foldl max 0
  let rest : Equation := ((List.range fresh).map (fun j => (row.1.getD j 0).bmod m) ++ [(m : Int)],row.2.bmod m)
  return divisions limit (solve rest rows) (count + 1)

private def equations (facts : List Expr) : MetaM (List Equation) :=
  Omega.OmegaM.run (cfg := {}) do
    let mut out := []
    for h in facts do
      let some (type,a,b) := (← instantiateMVars (← inferType h)).eq? | continue
      let whole := fun e => mkApp3 (mkConst ``Nat.cast [0]) (mkConst ``Int) (mkConst ``instNatCastInt) e
      let sides ← if type.isConstOf ``Nat then pure (whole a,whole b) else if type.isConstOf ``Int then pure (a,b) else continue
      let (x,_) ← Omega.asLinearCombo sides.1
      let (y,_) ← Omega.asLinearCombo sides.2
      out := Equation.minus (x.coeffs,x.const) 1 (y.coeffs,y.const) :: out
    return out

/-- A number that takes `omega` many divisions. -/
private def large (e : Expr) : Bool := (e.find? fun e => (lit? e).any (2^16 ≤ ·)).isSome

/-- The fact multiplies or divides by a large number. -/
private def scaled (t : Expr) : Bool :=
  (t.find? fun e => [``HMod.hMod,``HDiv.hDiv,``HMul.hMul,``HShiftRight.hShiftRight].any e.isAppOf && large e).isSome

/-- The facts without those that would keep `omega` busy forever. Mostly these are all of them. -/
def unchained (facts : List Expr) : MetaM (List Expr) := do
  let types ← facts.mapM fun h => return (h,← instantiateMVars (← inferType h))
  unless types.any (scaled ·.2) do return facts
  if divisions 9 (← equations facts) < 9 then return facts
  return types.filterMap fun (h,t) => if scaled t then none else some h

end Hence.Core.Tactic
