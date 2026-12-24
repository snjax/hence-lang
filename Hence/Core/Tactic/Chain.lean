import Hence.Core.Tactic.Model
import Hence.Core.Tactic.Ordered
import Hence.Core.Tactic.Report

/-! Equations on which `omega` would never stop.

If no coefficient of an equation is 1 or -1, `omega` divides it by the smallest one and names the rest. The new
unknown is a term with all unknowns before it, and going through such terms takes twice as long after each division.
`3*x = 2^32*y` needs 16 divisions and more than a minute, and a sum modulo 2^256 next to a product by 3 needs 127. The
heartbeats do not stop it. So the divisions are counted here first, on the coefficients alone, and an equation that
begins such a chain is left out. -/
namespace Hence.Core.Tactic
open Lean Meta

/-- The equation `Σ c x + k = 0`, with the number of each unknown and its coefficient, which is not zero. -/
structure Equation where
  terms : List (Nat × Int) := []
  const : Int := 0

namespace Equation

private def coeff (e : Equation) (x : Nat) : Int := (e.terms.lookup x).getD 0

private def add : List (Nat × Int) → Nat → Int → List (Nat × Int)
  | [],x,c => if c = 0 then [] else [(x,c)]
  | (y,d) :: ts,x,c => if x = y then if c + d = 0 then ts else (y,c+d) :: ts else (y,d) :: add ts x c

private def minus (e : Equation) (c : Int) (d : Equation) : Equation :=
  if c = 0 then e else ⟨d.terms.foldl (fun ts (x,b) => add ts x (-c*b)) e.terms,e.const - c*d.const⟩

/-- Divided by the common divisor. `none` if there is no solution. -/
private def normal (e : Equation) : Option Equation :=
  let g := e.terms.foldl (fun g (_,c) => g.gcd c.natAbs) 0
  if g = 1 then some e
  else if g = 0 then if e.const = 0 then some e else none
  else if e.const % g = 0 then some ⟨e.terms.map fun (x,c) => (x,c / g),e.const / g⟩ else none

/-- How many divisions `omega` needs to solve the equations, counted up to `limit`. Unknowns from `fresh` on are new. -/
partial def divisions (limit : Nat) (rows : List Equation) (fresh : Nat) (count := 0) : Nat := Id.run do
  if limit ≤ count then return count
  let mut best : Option (Nat × Nat × Equation) := none
  for r in rows do
    for (x,c) in r.terms do
      if best.all (c.natAbs < ·.1) then best := some (c.natAbs,x,r)
    if best.any (·.1 = 1) then break
  let some (least,x,row) := best | return count
  -- in the equation `by` the unknown has the coefficient 1 or -1
  let solve := fun (by_ : Equation) =>
    rows.foldr (fun r (rest : Option (List Equation)) => do
      let rest ← rest
      let c := r.coeff x
      if c = 0 then return r :: rest
      let r ← (r.minus (c * by_.coeff x) by_).normal
      return if r.terms.isEmpty then rest else r :: rest) (some [])
  if least = 1 then
    let some rows := solve row | return count
    return divisions limit rows fresh count
  let m := least + 1
  let rest : Equation := ⟨(row.terms.filterMap fun (y,c) => let c := c.bmod m; if c = 0 then none else some (y,c)) ++ [(fresh,(m : Int))],
    row.const.bmod m⟩
  let some rows := solve rest | return count
  return divisions limit rows (fresh+1) (count+1)

/-- Adds `c * e`. A remainder is what is left of the quotient, as `omega` reads it. -/
private partial def read (e : Expr) (c : Int) (x : Equation) : StateM (Ordered.Map Expr Nat) Equation := do
  if let some n := lit? e then return {x with const := x.const + c*n}
  if let some (a,b) := bin? e ``HAdd.hAdd then return ← read b c (← read a c x)
  if let some (a,b) := bin? e ``HMul.hMul then
    if let some n := lit? a then return ← read b (c*n) x
    if let some n := lit? b then return ← read a (c*n) x
  if let some (a,b) := bin? e ``HMod.hMod then
    if let some n := lit? b then
      if n ≠ 0 then return ← unknown (mkApp2 (mkConst ``Nat.div) a (mkNatLit n)) (-c*n) (← read a c x)
  if let some (a,b) := bin? e ``HDiv.hDiv then
    if let some n := lit? b then return ← unknown (mkApp2 (mkConst ``Nat.div) a (mkNatLit n)) c x
  unknown e c x
where
  unknown (e : Expr) (c : Int) (x : Equation) := do
    let known ← get
    let n := known.getD e known.size
    unless known.contains e do modify (·.insert e n)
    return {x with terms := add x.terms n c}

private def of (type a b : Expr) : StateM (Ordered.Map Expr Nat) (Option Equation) := do
  unless type.isConstOf ``Nat do return none
  return some (← read b (-1) (← read a 1 {}))

end Equation

/-- The fact multiplies or divides by a number that takes `omega` many divisions. -/
private def scaled (t : Expr) : Bool :=
  (t.find? fun e => [``HMod.hMod,``HDiv.hDiv,``HMul.hMul].any fun op => (bin? e op).any fun (a,b) =>
    [a,b].any fun e => (lit? e).any (2^16 ≤ ·)).isSome

/-- The facts without the equations that would keep `omega` busy forever. Mostly these are all of them. -/
def unchained (facts : List Expr) : MetaM (List Expr) := do
  let types ← facts.mapM fun h => return (← instantiateMVars (← inferType h)).eq?
  unless types.any fun t => t.any fun (_,a,b) => scaled a || scaled b do return facts
  let (rows,known) := (types.mapM fun t => match t with | some (type,a,b) => Equation.of type a b | none => pure none).run ∅
  let limit := 9
  if Equation.divisions limit (rows.filterMap (· >>= (·.normal))) known.size < limit then return facts
  let mut kept := []
  let mut out := []
  for (h,row) in facts.zip rows do
    if let some e := row >>= (·.normal) then
      if Equation.divisions limit (e :: kept) known.size = limit then
        if Verify.hence.core.steps.get (← getOptions) then
          Verify.say m!"    omega without {← Verify.brief (← instantiateMVars (← inferType h))}"
        continue
      kept := e :: kept
    out := h :: out
  return out.reverse

end Hence.Core.Tactic
