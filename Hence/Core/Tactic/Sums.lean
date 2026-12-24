import Hence.Core.Tactic.Arith

/-!
Bounds of sums inside products.

A bound of a sum is read off its addends one by one. If `a` and `r` are both at most `n` this gives `2*n`,
also when the facts say that `a+r+c ≤ n`: a deposit fills what is left up to a cap. A linear solver sees this
at once, but not inside of a product, where every factor would bring its own 2. So before a product is compared
with a number, each sum in it is asked whether it stays below the bound of its largest addend.
-/
namespace Hence.Core.Tactic
open Lean Meta

private partial def addends (e : Expr) (out : Array Expr := #[]) : Array Expr :=
  match bin? e ``HAdd.hAdd with
  | some (a,b) => addends b (addends a out)
  | none => out.push e

/-- The sums that are factors in a product of `e`, or what such a factor is taken from. -/
private partial def factors (e : Expr) (inside := false) (out : Array Expr := #[]) : Array Expr :=
  if let some (a,b) := bin? e ``HMul.hMul then factors b true (factors a true out)
  else if let some (a,b) := bin? e ``HAdd.hAdd then
    if inside then (if out.contains e then out else out.push e) else factors b false (factors a false out)
  -- a bound of a difference comes from the greater number
  else if let some (a,_) := bin? e ``HSub.hSub then factors a inside out
  else out

/-- Puts better bounds of the sums in a product into the table. The answer is whether there is one. -/
def recordSums (e : Expr) : M Bool := do
  let mut found := false
  for x in factors e do
    let tag := mkApp (mkConst `sum) x
    if (← get).asked.contains tag then continue
    modify fun s => {s with asked := s.asked.insert tag none}
    let some (whole,_) ← hi x | continue
    let mut top := 0
    for a in addends x do
      if let some (n,_) ← hi a then top := max top n
    if whole ≤ top then continue
    let some h ← linear (mkNatLE x (mkNatLit top)) | continue
    found := true
    modify fun s => {s with
      above := s.above.insert x ((s.above.getD x #[]).push (mkNatLit top,h))
      hi := s.hi.filter fun t _ => (t.find? (· == x)).isNone}
  return found

/-- `e ≤ n` for a number `n`, with better bounds of the sums in the products of `e`. -/
def sumsLe? (e n : Expr) : M (Option Expr) := do
  if (lit? n).isNone then return none
  unless ← recordSums e do return none
  quickLe e n

end Hence.Core.Tactic
