import Hence.Core.Tactic.Model
import Hence.Core.Math.Cut

/-!
Unknowns on which the choices of a long path depend.

Code without jumps selects one of a few values by arithmetic, `(if i = 0 then 1 else 0) * (a ^^^ b)`. All that is
computed from such a value has every case in it, and so has the condition of a solver that the specification states
with `if k = i then y else x[k]`. A goal about it takes the cases apart again and again. With a number for `i`
nothing is left to choose, and a pool has only two or three numbers.
-/
namespace Hence.Core.Verify
open Lean Core.Tactic

/-- Whether a path has a solver or many operations. It pays there to bring the facts into a form of their own first. -/
def long? (facts : Array Expr) : Bool :=
  let operations := facts.filter fun t => (eq? t).any fun (a,b) => a.isFVar && !b.isFVar
  operations.size > 32 || facts.any (·.isAppOf ``Math.Top)

/-- The unknown and the number that a condition compares. -/
private def comparison? (c : Expr) : Option (Expr × Expr) := do
  let (a,b) ← eq? c
  let (x,n) := if a.isFVar then (a,b) else (b,a)
  guard (x.isFVar && (lit? n).isSome)
  return (x,n)

/-- The comparisons of unknowns with numbers in the choices of a term. -/
private partial def choices (e : Expr) (out : Array (Expr × Expr) := #[]) : Array (Expr × Expr) :=
  match e with
  | .app f a =>
    let out := match if e.isAppOfArity ``ite 5 then comparison? (e.getArg! 1) else none with
      | some p => if out.contains p then out else out.push p
      | none => out
    choices a (choices f out)
  | .lam _ t b _ | .forallE _ t b _ => choices b (choices t out)
  | .mdata _ a | .proj _ _ a => choices a out
  | _ => out

/-- Numbers for the unknowns on which at least four facts of a long path depend by a choice, if an unknown is compared
with four of them at most. `computed` tells the words that the path computes: these stay, or their operation is lost. -/
def chosen (facts : Array Expr) (computed : Expr → Bool) : Array (Expr × Expr) := Id.run do
  unless long? facts do return #[]
  let mut found : Array (Expr × Array Expr × Nat) := #[]
  for t in facts do
    let pairs := choices t
    let mut seen : Array Expr := #[]
    for (x,n) in pairs do
      let new := !seen.contains x
      if new then seen := seen.push x
      match found.findIdx? (·.1 == x) with
      | some i => found := found.modify i fun (x,ns,k) =>
        (x,if ns.contains n then ns else ns.push n,if new then k+1 else k)
      | none => found := found.push (x,#[n],1)
  return (found.filter fun (x,ns,k) => k ≥ 4 && ns.size ≤ 4 && !computed x).flatMap fun (x,ns,_) => ns.map (x,·)

end Hence.Core.Verify
