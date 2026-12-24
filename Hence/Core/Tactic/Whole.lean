import Hence.Core.Tactic.Arith

/-!
A number that the code holds in two words.

Where paths meet, the compiler says what two words are together: `x + y*2^256 = D`. This defines both of them, since
`x` is a word: they are the remainder and the quotient of `D`. As an equation between a sum and a number it helps no
goal, and a search for sample values has to guess the words. As definitions the ordinary rules apply, and if `D` is
below `2^256`, the high word is zero.
-/
namespace Hence.Core.Tactic
open Lean Meta

namespace Whole
variable {x y m D : Nat}

theorem low (h : x < m) (e : x + y*m = D) : x = D % m := by
  rw [← e,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]
theorem high (h : x < m) (e : x + y*m = D) : y = D / m := by
  rw [← e,Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt h),Nat.div_eq_of_lt h,Nat.zero_add]
theorem turned (e : x + m*y = D) : x + y*m = D := by rw [Nat.mul_comm]; exact e

/-- `x`, `y`, `D` and the proof of `x + y*2^256 = D`, if the fact has this form in some order. -/
private def law? (p h : Expr) : Option (FVarId × FVarId × Expr × Expr × Expr) := do
  let (a,b) ← eq? p
  let sum (s D h : Expr) : Option (FVarId × FVarId × Expr × Expr × Expr) := do
    let (.fvar x,t) ← bin? s ``HAdd.hAdd | none
    let (u,v) ← bin? t ``HMul.hMul
    let word (e : Expr) := lit? e == some EVM.modulus
    let (.fvar y,m,h) ← if word v then some (u,v,h) else if word u then some (v,u,mkAppN (mkConst ``turned) #[.fvar x,v,u,D,h]) else none
      | none
    guard (x != y && !D.containsFVar x && !D.containsFVar y)
    return (x,y,m,D,h)
  sum a b h <|> sum b a (mkApp4 (mkConst ``Eq.symm [1]) (mkConst ``Nat) a b h)

/-- Puts the two definitions in place of such a fact. A word that has another definition keeps that one. -/
def apart (facts : Array (Expr × Expr)) : Array (Expr × Expr) := Id.run do
  let mut defined := definitions (facts.map (·.1))
  let mut out := #[]
  for (p,h) in facts, i in [0:facts.size] do
    let some (x,y,m,D,e) := law? p h | out := out.push (p,h); continue
    let small := facts.findSome? fun (q,k) => match rel? q ``LT.lt with
      | some (.fvar v,n) => if v == x && n == m then some k else none
      | _ => none
    let some small := small | out := out.push (p,h); continue
    if defined.contains x || defined.contains y then out := out.push (p,h); continue
    defined := (defined.insert x i).insert y i
    let args := #[.fvar x,.fvar y,m,D,small,e]
    out := out ++ #[(mkNatEq (.fvar x) (mkNatMod D m),mkAppN (mkConst ``low) args),
      (mkNatEq (.fvar y) (mkNatDiv D m),mkAppN (mkConst ``high) args)]
  return out

end Whole
end Hence.Core.Tactic
