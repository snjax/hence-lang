import Hence.Core.Tactic.Division
import Hence.Core.Tactic.Slope
import Hence.Core.Math.Quadratic

/-! Equations of degree two that are solved by one square root, see `Math.Quadratic`. -/
namespace Hence.Core.Tactic
open Lean Meta Math

/-- `a` and `p` with `e = a*z + p`. -/
private partial def linear? (z e : Expr) : Option (Expr × Expr) := do
  let zero := mkNatLit 0
  if e == z then return (mkNatLit 1,zero)
  if !e.containsFVar z.fvarId! then return (zero,e)
  let plus (a b : Expr) := if a == zero then b else if b == zero then a else mkNatAdd a b
  if let some (u,v) := bin? e ``HAdd.hAdd then
    let ((a,p),(b,q)) := (← linear? z u,← linear? z v)
    return (plus a b,plus p q)
  let (u,v) ← bin? e ``HMul.hMul
  let (e,c) := if v.containsFVar z.fvarId! then (v,u) else (u,v)
  guard !(c.containsFVar z.fvarId!)
  let (a,p) ← linear? z e
  let times (a : Expr) := if a == zero then a else if a == mkNatLit 1 then c else mkNatMul c a
  return (times a,times p)

/-- The other factors of a product that has `z` once. -/
private partial def others? (z e : Expr) : Option Expr := do
  if e == z then return mkNatLit 1
  let (u,v) ← bin? e ``HMul.hMul
  let (e,c) := if v.containsFVar z.fvarId! then (v,u) else (u,v)
  guard !(c.containsFVar z.fvarId!)
  let f ← others? z e
  return if f == mkNatLit 1 then c else mkNatMul c f

/-- `a`, `p` and `c` with `e = a*(z*z) + p*z + c`. -/
private partial def second? (z e : Expr) : Option (Expr × Expr × Expr) := do
  let (zero,one) := (mkNatLit 0,mkNatLit 1)
  if e == z then return (zero,one,zero)
  if !e.containsFVar z.fvarId! then return (zero,zero,e)
  let plus (a b : Expr) := if a == zero then b else if b == zero then a else mkNatAdd a b
  let times (a b : Expr) := if a == zero || b == zero then zero else if a == one then b else if b == one then a else mkNatMul a b
  if let some (u,v) := bin? e ``HAdd.hAdd then
    let ((a,p,c),(a',p',c')) := (← second? z u,← second? z v)
    return (plus a a',plus p p',plus c c')
  let (u,v) ← if let some (u,n) := bin? e ``HPow.hPow then if lit? n == some 2 then some (u,u) else none else bin? e ``HMul.hMul
  let ((a,p,c),(a',p',c')) := (← second? z u,← second? z v)
  guard (times a a' == zero && times a p' == zero && times p a' == zero)
  return (plus (times a c') (plus (times p p') (times c a')),plus (times p c') (times c p'),times c c')

/-- The first of the roots that are found, each the last number with `z*z ≤ n`, for which `use` has a result. -/
private def rootWith? {α : Type} (splits : Nat) (use : Expr → Expr → Expr → M (Option α)) : M (Option α) := do
  for (p,h) in (← get).raw do
    let_expr Math.Top Q s := p | continue
    let some (n,form) ← withLocalDeclD `z Nat.mkType fun z => do
      let r ← normalize (Q.beta #[z])
      let some (l,n) := rel? r.expr ``LE.le | return none
      unless (bin? l ``HMul.hMul).any (fun (a,b) => a == z && b == z) && !n.containsFVar z.fvarId! do return none
      let form ← withLocalDeclD `h r.expr fun h => do mkLambdaFVars #[z,h] (← mkAppM ``Eq.mpr #[← r.getProof,h])
      return some (n,form) | continue
    let here ← mkFreshExprSyntheticOpaqueMVar (mkNatLE (mkNatMul s s) n)
    unless ← quickly (return (← solve here.mvarId! (Nat.max 1 splits)).isNone) do continue
    if let some r ← use n s (mkAppN (mkConst ``Babylon.Is.of) #[Q,n,s,h,← instantiateMVars here,form]) then return some r
  return none

/-- The number `n` for the discriminant of `a*(z*z) + p*z ≤ q*z + C`. -/
private def discriminant (a p q C : Expr) : Expr :=
  let square (x : Expr) := mkNatMul x x
  mkNatAdd (mkNatAdd (square (mkNatSub p q)) (square (mkNatSub q p))) (mkNatMul (mkNatLit 4) (mkNatMul a C))

/-- Proves `IsMax P y` or `IsMin P y` for a condition of degree two whose solution `y` comes from the root of the
discriminant. The coefficients are read from the condition itself. -/
def greatest? (g : MVarId) (max : Bool) (P y : Expr) (splits : Nat) : M Bool := g.withContext do
  let one := mkNatLit 1
  let some (a,p,c,q,r) ← withLocalDeclD `z Nat.mkType fun z => do
      let body := (← normalize (P.beta #[z])).expr
      let some (l,r,strict) := (match rel? body ``LE.le with
        | some (l,r) => some (l,r,false)
        | none => (rel? body ``LT.lt).map fun (l,r) => (l,r,true)) | return none
      -- the solutions are the numbers up to `y`, or those from `y` on
      let (l,r) := if max then (l,r) else (r,l)
      let (some (a,p,c),some (b,q,r)) := (second? z l,second? z r) | return none
      if lit? a == some 0 || lit? b != some 0 then return none
      return some (a,p,if strict == max then mkNatAdd c one else c,q,r)
    | return false
  let done ← rootWith? splits fun n s root => do
    let goal (p : Expr) := mkFreshExprSyntheticOpaqueMVar p
    let ok ← quickly do
      let pos ← goal (mkNatLT (mkNatLit 0) a)
      let some_ ← goal (mkNatLE c r)
      let same ← goal (← withLocalDeclD `z Nat.mkType fun z => do
        let up := mkNatAdd (mkNatAdd (mkNatMul a (mkNatMul z z)) (mkNatMul p z)) c
        let down := mkNatAdd (mkNatMul q z) r
        mkForallFVars #[z] (mkIff (P.beta #[z]) (if max then mkNatLE up down else mkNatLT down up)))
      let number ← goal (mkNatEq n (discriminant a p q (mkNatSub r c)))
      let found := mkNatDiv (mkNatSub (mkNatAdd s q) p) (mkNatMul (mkNatLit 2) a)
      let here ← goal (← mkArrow (mkNatLE p (mkNatAdd s q)) (mkNatEq y (if max then found else mkNatAdd found one)))
      unless (← solveAll ([number,pos,some_,here,same].map (·.mvarId!)) splits).isNone do return false
      g.assign (mkAppN (mkConst (if max then ``Babylon.Is.greatest else ``Babylon.Is.least))
        #[P,n,a,p,q,c,r,s,y,root,pos,some_,same,number,here])
      return true
    return if ok then some () else none
  return done.isSome

/-- Opens `Halving.Inv P H y (y+1)` for a number `y` that comes from the root `s` of the discriminant. -/
def quadratic? (g : MVarId) (splits : Nat) : M (Option (Option Open)) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let some (n,s,root) ← rootWith? splits fun n s root => return some (n,s,root) | return none
  let (P,H,y) := (t.getArg! 0,t.getArg! 1,t.getArg! 2)
  let goals? ← withLocalDeclD `z Nat.mkType fun z => do
    let body := (P.beta #[z]).headBeta
    let some (rule,Y,c,r) := (match rel? body ``LT.lt with
      | some (Y,r) => some (``Halving.quadratic_lt,Y,none,r)
      | none => do
        let (l,r) ← rel? body ``LE.le
        let (Y,c) ← bin? l ``HAdd.hAdd
        return (``Halving.quadratic_le,Y,some c,r)) | return none
    let some (A,B,f,form) := Slope.difference? z Y | return none
    let some F := others? z f | return none
    let some (a,p) := linear? z A | return none
    if B.containsFVar z.fvarId! || r.containsFVar z.fvarId! || c.any (·.containsFVar z.fvarId!) then return none
    let goal (p : Expr) := mkFreshExprSyntheticOpaqueMVar p
    let all (p : Expr) : MetaM Expr := do goal (← mkForallFVars #[z] p)
    let sub := mkNatSub
    let less := match c with | some c => sub r c | none => sub r (mkNatLit 1)
    let number := mkNatEq n (discriminant a p B (mkNatDiv less F))
    let some_ := match c with | some c => mkNatLE c r | none => mkNatLT (mkNatLit 0) r
    let here ← mkArrow (mkNatLE p (mkNatAdd s B)) (mkNatEq y (mkNatDiv (sub (mkNatAdd s B) p) (mkNatMul (mkNatLit 2) a)))
    let gs ← [mkNatLT (mkNatLit 0) a,mkNatLT (mkNatLit 0) F,some_].mapM fun p => goal p
    let after ← [mkNot (P.beta #[H]).headBeta,number,here].mapM fun p => goal p
    let up ← all (mkNatEq (mkNatMul f A) (mkNatMul F (mkNatAdd (mkNatMul a (mkNatMul z z)) (mkNatMul p z))))
    let down ← all (mkNatEq (mkNatMul f B) (mkNatMul F (mkNatMul B z)))
    let fn (e : Expr) := mkLambdaFVars #[z] e
    let consts := match c with | some c => #[c,r] | none => #[r]
    let args := #[← fn Y,← fn f,← fn A,← fn B,H,n,a,p,B,F] ++ consts ++ #[s,y] ++ gs.toArray ++
      #[root,after[1]!,after[2]!,after[0]!,← fn form,up,down]
    return some (mkAppN (mkConst rule) args,(gs ++ [up,down] ++ after).map (·.mvarId!))
  let some (proof,goals) := goals? | return none
  let saved ← (saveState : MetaM _)
  let e ← inferType proof
  unless ← isDefEq t e do saved.restore; return none
  g.assign proof
  return some (← solveAll goals splits)

end Hence.Core.Tactic
