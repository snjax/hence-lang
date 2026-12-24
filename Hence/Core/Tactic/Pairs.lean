import Hence.Core.Tactic.Machine

/-!
Numbers that arrive in several words. If `a + m*b` occurs and `a < m`, the words `a` and `b` are the
remainder and the quotient of one number. The goal is stated for that number, so an argument of two
words is treated like a computed one.
-/
namespace Hence.Core.Tactic
open Lean Meta

theorem as_pair {m a b : Nat} (C : Nat → Nat → Prop) (h : a < m) (k : ∀ n, C (n%m) (n/m)) : C a b := by
  have := k (a+m*b)
  rwa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt h),
    Nat.div_eq_of_lt h,Nat.zero_add] at this

/-- The exponent `i` of a coefficient `modulus^i`. -/
private def place (e : Expr) : Option Nat :=
  if e.isConstOf ``EVM.modulus then some 1 else
  match bin? e ``HPow.hPow with
  | some (b,k) => if b.isConstOf ``EVM.modulus then lit? k else none
  | none => (lit? e).bind fun n => if n = 2^n.log2 && n.log2 % 256 = 0 then some (n.log2/256) else none

/-- The variables of a sum `a + m*b + m^2*c + …`, lowest first. -/
private partial def wordsOf (e : Expr) : Option (Array FVarId) := do
  let rec summands (e : Expr) : List Expr := match bin? e ``HAdd.hAdd with
    | some (a,b) => summands a ++ summands b
    | none => [e]
  let ts := summands e
  guard (ts.length ≥ 2)
  let mut out := #[]
  for t in ts do
    let (i,v) ← match bin? t ``HMul.hMul with
      | some (c,v) => match place c with
        | some i => some (i,v)
        | none => (place v).map ((·,c))
      | none => some (0,t)
    guard (i = out.size && v.isFVar && !out.contains v.fvarId!)
    out := out.push v.fvarId!
  return out

private partial def findWords (e : Expr) (good : Array FVarId → Bool) : Option (Array FVarId) :=
  match e.find? fun t => (bin? t ``HAdd.hAdd).isSome && (wordsOf t).any good with
  | some t => wordsOf t
  | none => none

/-- States the goal for whole numbers instead of their words. -/
partial def joinWords (g : MVarId) (fuel : Nat := 40) : MetaM MVarId := g.withContext do
  if fuel = 0 then return g
  let mut hyps := #[]
  let mut small : Std.HashMap FVarId Expr := {}
  let mut defined : Std.HashSet FVarId := {}
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless ← isFact d.type do continue
    let t ← instantiateMVars d.type
    hyps := hyps.push (d.fvarId,t)
    if let some (.fvar v,m) := rel? t ``LT.lt then
      if place m = some 1 then small := small.insert v d.toExpr
    if let some (.fvar v,_) := eq? t then defined := defined.insert v
  let goal ← instantiateMVars (← g.getType)
  let good (vs : Array FVarId) := vs.all (!defined.contains ·) && vs.pop.all small.contains
  let some vs := (hyps.map (·.2) |>.push goal).findSome? (findWords · good) | return g
  let a := vs[vs.size-2]!
  let b := vs[vs.size-1]!
  let some h := small[a]? | return g
  let some (_,m) := rel? (← instantiateMVars (← inferType h)) ``LT.lt | return g
  let own := hyps.filter fun (_,t) => t.containsFVar a || t.containsFVar b
  let hs := own.map fun (v,_) => mkFVar v
  let motive ← mkLambdaFVars #[.fvar a,.fvar b] (← mkForallFVars hs goal)
  let name := (← a.getUserName).appendAfter s!"_{← b.getUserName}"
  let next ← withLocalDeclD name (mkConst ``Nat) fun n => do
    mkForallFVars #[n] (motive.beta #[← mkAppM ``HMod.hMod #[n,m],← mkAppM ``HDiv.hDiv #[n,m]])
  let new ← mkFreshExprSyntheticOpaqueMVar next
  g.assign (mkAppN (mkAppN (mkConst ``as_pair) #[m,.fvar a,.fvar b,motive,h,new]) hs)
  let rest ← new.mvarId!.tryClearMany (own.map (·.1) ++ #[a,b])
  let (_,rest) ← rest.introNP (1+hs.size)
  joinWords rest (fuel-1)

end Hence.Core.Tactic
