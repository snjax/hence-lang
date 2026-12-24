import Hence.Core.Math.Basic
import Lean

/-! A choice of the specification that the code has not made yet.

A path can fail before the code searches for a number that the specification
picks earlier. Then no loop has found the number, and it does not matter which
one it is. But one has to exist, because without it the specification fails too,
and for another reason. `sides` proposes the numbers that show it, and the
arithmetic checks them. -/
namespace Hence.Core
open Lean

/-- Some number fits, and none above `b` does. -/
theorem Math.max_meets {P : Nat → Prop} (none_ : ¬ ∃ t, IsMax P t) (z b : Nat) (fits : P z) (top : ∀ z, P z → z ≤ b) :
    False := none_ (isMax_exists.mpr ⟨⟨z,fits⟩,b,top⟩)

/-- Some number fits. -/
theorem Math.min_meets {P : Nat → Prop} (none_ : ¬ ∃ t, IsMin P t) (z : Nat) (fits : P z) : False :=
  none_ (isMin_exists.mpr ⟨z,fits⟩)

/-- The sides of the comparisons in a constraint that do not depend on the number itself. -/
partial def Exec.sides (P : Expr) : Array Expr :=
  let rec go (e : Expr) (out : Array Expr) : Array Expr :=
    match e.getAppFnArgs with
    | (``And,#[a,b]) | (``Or,#[a,b]) => go b (go a out)
    | (``Not,#[a]) => go a out
    | (``LE.le,#[_,_,a,b]) | (``LT.lt,#[_,_,a,b]) | (``GE.ge,#[_,_,a,b]) | (``GT.gt,#[_,_,a,b]) | (``Eq,#[_,a,b]) =>
      #[a,b].foldl (fun out x => if x.hasLooseBVars || out.contains x then out else out.push x) out
    | _ => out
  match P with
  | .lam _ _ b _ => go b #[]
  | _ => #[]

end Hence.Core
