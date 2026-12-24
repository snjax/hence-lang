import Hence.Core.Tactic.Parts

/-!
Code tests one product and computes with another one that has the same factors. That the tested product is not
zero says the same about each of its factors, and it does not matter whether a word was long enough for it. The
test itself does not lie behind the second product, so a search for a proof would read it only together with
everything else around the goal, and would multiply it out.
-/
namespace Hence.Core.Tactic
open Lean Meta

namespace Factors

theorem left {a b : Nat} (h : ¬a*b = 0) : ¬a = 0 := fun e => h (by rw [e,Nat.zero_mul])
theorem right {a b : Nat} (h : ¬a*b = 0) : ¬b = 0 := fun e => h (by rw [e,Nat.mul_zero])
theorem rest {a n : Nat} (h : ¬a % n = 0) : ¬a = 0 := fun e => h (by rw [e,Nat.zero_mod])
theorem over {a b : Nat} (h : ¬a / b = 0) : ¬a = 0 := fun e => h (by rw [e,Nat.zero_div])
theorem under {a b : Nat} (h : ¬a / b = 0) : ¬b = 0 := fun e => h (by rw [e,Nat.div_zero])
theorem named {w e : Nat} (d : w = e) (h : ¬w = 0) : ¬e = 0 := d ▸ h
theorem positive {w : Nat} (h : 0 < w) : ¬w = 0 := Nat.ne_of_gt h

/-- The number of which the fact says that it is not zero, with the proof in one form. -/
def tested? (p h : Expr) : Option (Expr × Expr) :=
  match p.getAppFnArgs with
  | (``Not,#[q]) => (eq? q).bind fun (a,b) => if lit? b == some 0 then some (a,h) else none
  | (``Ne,#[_,a,b]) => if lit? b == some 0 && (eq? (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) a b)).isSome then some (a,h) else none
  | (``LT.lt,#[t,_,a,b]) => if t.isConstOf ``Nat && lit? a == some 0 then some (b,mkApp2 (mkConst ``positive) b h) else none
  | (``LE.le,#[t,_,a,b]) => if t.isConstOf ``Nat && lit? a == some 1 then some (b,mkApp2 (mkConst ``positive) b h) else none
  | _ => none

/-- The words among the factors of `e` that are not products themselves, each with a proof that it is not zero. -/
partial def of (definition : FVarId → Option (Expr × Expr)) (e h : Expr) (inside := false) :
    StateM (Std.HashSet FVarId × Array (Expr × Expr)) Unit := do
  let each (rules : List (Name × Expr)) := do
    let args := e.getAppArgs
    for (rule,x) in rules do of definition x (mkAppN (mkConst rule) #[args[4]!,args[5]!,h]) true
  match e.getAppFnArgs with
  | (``HMul.hMul,#[_,_,_,_,a,b]) => each [(``left,a),(``right,b)]
  | (``HMod.hMod,#[_,_,_,_,a,_]) => each [(``rest,a)]
  | (``HDiv.hDiv,#[_,_,_,_,a,b]) => each [(``over,a),(``under,b)]
  | _ =>
    let .fvar x := e | return
    if (← get).1.contains x then return
    modify fun (seen,out) => (seen.insert x,out)
    if let some (t,d) := definition x then
      if t.isAppOf ``HMul.hMul || t.isAppOf ``HMod.hMod || t.isAppOf ``HDiv.hDiv then
        return ← of definition t (mkAppN (mkConst ``named) #[e,t,d,h]) true
    if inside then modify fun (seen,out) => (seen,out.push (e,h))

end Factors

/-- States of the factors of a tested product that they are not zero. -/
def nonzero (goal : MVarId) : MetaM MVarId := goal.withContext do
  let mut facts := #[]
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      let p ← instantiateMVars d.type
      if ← isProp p then facts := facts.push (p,d.toExpr)
  let tests := facts.filterMap fun (p,h) => Factors.tested? p h
  if tests.isEmpty then return goal
  let places := definitions (facts.map (·.1))
  let definition (x : FVarId) : Option (Expr × Expr) := do
    let (p,h) ← facts[← places[x]?]?
    let (a,b) ← eq? p
    guard (a == .fvar x)
    return (b,h)
  let known := tests.map (·.1)
  let (_,_,new) := (tests.forM fun (e,h) => Factors.of definition e h).run ({},#[]) |>.run
  let mut g := goal
  for (x,h) in new do
    unless known.contains x do
      g := (← haveFact g `factor (mkNot (mkNatEq x (mkNatLit 0))) h).2
  return g

end Hence.Core.Tactic
