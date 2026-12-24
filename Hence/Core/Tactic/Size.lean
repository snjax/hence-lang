import Hence.Core.Tactic.Arith
import Hence.Core.Math.Size

/-!
A limit for a number that stands on both sides of a comparison.

The solution of a curve is known by `x^4 + 3*A*x*Q ≤ (3*A*S + x)*Q`. The right side has no limit as long as `x`
has none. With limits for `A`, `S` and `Q` it is a polynomial in `x` of a smaller degree, and `Math.Size` has the
theorem for it. Terms in which `x` stands in another way get their own limit, if they have one.
-/
namespace Hence.Core.Tactic
open Lean Meta Math

/-- A polynomial in `x` that is at least `e`, as a term and as its coefficients. -/
partial def grown (x e : Expr) : M (Option (Expr × List Nat × Expr)) := do
  let C (n : Name) (as : Array Expr) : Expr := mkAppN (mkConst n) as
  let two (op rule : Name) (f : List Nat → List Nat → List Nat) (a b : Expr) := do
    let some (p,p',h) ← grown x a | return none
    let some (q,q',g) ← grown x b | return none
    return some (C op #[p,q],f p' q',C rule #[a,b,x,p,q,h,g])
  if e == x then return some (toExpr [0,1],[0,1],C ``Poly.of_self #[x])
  if (e.find? (· == x)).isSome then
    if let some (a,b) := bin? e ``HAdd.hAdd then return ← two ``Poly.add ``Poly.of_add Poly.add a b
    if let some (a,b) := bin? e ``HMul.hMul then return ← two ``Poly.mul ``Poly.of_mul Poly.mul a b
    if let some (a,n) := bin? e ``HPow.hPow then
      if let some n := (lit? n).filter (· ≤ 16) then
        let some (p,p',h) ← grown x a | return none
        return some (C ``Poly.power #[p,mkNatLit n],Poly.power p' n,C ``Poly.of_power #[a,x,p,h,mkNatLit n])
    for (op,rule) in [(``HSub.hSub,``Poly.of_less),(``HDiv.hDiv,``Poly.of_part)] do
      if let some (a,b) := bin? e op then
        let some (p,p',h) ← grown x a | return none
        return some (p,p',C rule #[a,b,x,p,h])
  let some (n,h) ← hi e | return none
  return some (toExpr [n],[n],C ``Poly.of_limit #[e,mkNatLit n,x,h])

/-- The least limit for `x` that follows from `x^k ≤ b`, if `x` stands in `b` too. -/
def size? (x : Expr) (k : Nat) (b pf : Expr) : M (Option (Nat × Expr)) := do
  unless (b.find? (· == x)).isSome do return none
  let some (p,p',h) ← grown x b | return none
  let some e := (List.range 1024).find? fun e => Poly.limits p' k (2^e-1) | return none
  let r := (List.range e).reverse.foldl (fun r i => if Poly.limits p' k (r-2^i) then r-2^i else r) (2^e-1)
  return some (r,mkAppN (mkConst ``Poly.size) #[p,x,mkNatLit k,b,mkNatLit r,pf,h,
    mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)])

end Hence.Core.Tactic
