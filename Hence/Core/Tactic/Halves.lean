import Hence.Core.Tactic.Model

/-!
Two tests that compare two numbers of two words.

The code compares the high words first and then, if they agree, the low ones. A path has a fact for each test.
Together they are one comparison of the numbers, and apart they say much less: the second one has two cases,
and every goal would take them apart again.
-/
namespace Hence.Core.Tactic
open Lean Meta

namespace Halves
variable {a b c d : Nat}

theorem both (h : a ≤ b) (k : ¬(a = b ∧ d < c)) : a ≤ b ∧ (¬a = b ∨ c ≤ d) := by omega
theorem both' (h : a ≤ b) (k : ¬(b = a ∧ d < c)) : a ≤ b ∧ (¬a = b ∨ c ≤ d) := by omega

/-- `a ≤ b`, also from `¬b < a`, with a proof. -/
private def le? (p h : Expr) : Option (Expr × Expr × Expr) :=
  if let some (a,b) := rel? p ``LE.le then some (a,b,h) else do
    let (b,a) ← rel? (← p.not?) ``LT.lt
    return (a,b,mkApp3 (mkConst ``Nat.le_of_not_lt) b a h)

/-- Puts such pairs of facts together. The one about the low words gives way to both. -/
def join (facts : Array (Expr × Expr)) : Array (Expr × Expr) := Id.run do
  let mut gone : Array Nat := #[]
  let mut out := facts
  for h : i in [0:facts.size] do
    let (p,k) := facts[i]
    let some (.app (.app (.const ``And _) s) r) := p.not? | continue
    let some (x,y) := eq? s | continue
    let some (d,c) := rel? r ``LT.lt | continue
    for h : j in [0:facts.size] do
      if gone.contains j then continue
      let some (a,b,le) := le? facts[j].1 facts[j].2 | continue
      let some rule := if x == a && y == b then some ``both else if x == b && y == a then some ``both' else none | continue
      let whole := mkAnd (mkNatLE a b) (mkOr (mkNot (mkNatEq a b)) (mkNatLE c d))
      out := out.set! i (whole,mkAppN (mkConst rule) #[a,b,c,d,le,k])
      gone := gone.push j
      break
  return (out.zipIdx.filter fun (_,j) => !gone.contains j).map (·.1)

end Halves
end Hence.Core.Tactic
