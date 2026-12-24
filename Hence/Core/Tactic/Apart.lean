import Hence.Core.Tactic.Optima

/-! Questions about an optimum with a choice inside that does not depend on the unknown.

An amplification that moves between two moments is a number with two conditions, and it stands in the
condition of the optimum several times. That the optimum exists needs only that this number is positive.
So each such choice becomes a variable, with this one fact if it can be proved, and the conditions inside
never meet those of the question itself. -/
namespace Hence.Core.Tactic.Optima
open Lean Meta

/-- The largest choices between numbers that do not mention the unknown. -/
private partial def choices (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  if e.isAppOfArity ``ite 5 && !e.hasLooseBVars && (e.getArg! 0).isConstOf ``Nat then
    if acc.contains e then acc else acc.push e
  else match e with
    | .app f a => choices a (choices f acc)
    | .lam _ _ b _ => choices b acc
    | .mdata _ a => choices a acc
    | _ => acc

/-- Proves that an optimum exists for any numbers in the place of its choices. `t` is the question. -/
def apart (g : MVarId) (t P : Expr) (attempt : MVarId → M Bool) : M Bool := g.withContext do
  let cs := choices P
  if cs.isEmpty then return false
  let mut args := #[]
  let mut known := #[]
  for c in cs do
    let p := mkNatLE (mkNatLit 1) c
    let m ← mkFreshExprSyntheticOpaqueMVar p
    let ok ← attempt m.mvarId!
    known := known.push ok
    args := args.push c
    if ok then args := args.push (← instantiateMVars m)
  let general ← withLocalDeclsDND (cs.map fun _ => (`choice,mkConst ``Nat)) fun vs => do
    let t := t.replace fun e => (cs.findIdx? (· == e)).map (vs[·]!)
    let mut out := t
    for i in (List.range vs.size).reverse do
      if known[i]! then out ← mkArrow (mkNatLE (mkNatLit 1) vs[i]!) out
      out ← mkForallFVars #[vs[i]!] out
    return out
  let m ← mkFreshExprSyntheticOpaqueMVar general
  unless ← attempt m.mvarId! do return false
  g.assign (mkAppN (← instantiateMVars m) args)
  return true

theorem min_starts {P : Nat → Prop} {y : Nat} (h : Math.IsMin P y) (lt : 0 < y) : ¬ P 0 := fun p =>
  Nat.not_le_of_lt lt (h.2 0 p)
theorem min_pos {P : Nat → Prop} {y : Nat} (h : Math.IsMin P y) (no : ¬ P 0) : 0 < y :=
  Nat.pos_of_ne_zero fun z => no (z ▸ h.1)
theorem from_start {P : Nat → Prop} {y : Nat} {t : Prop} (h : Math.IsMin P y) (lt : 0 < y) (more : ¬ P 0 → t) : t :=
  more (min_starts h lt)
theorem from_zero {P : Nat → Prop} {y : Nat} {t : Prop} (h : Math.IsMin P y) (zero : y = 0 → t)
    (more : 0 < y → ¬ P 0 → t) : t :=
  (Nat.eq_zero_or_pos y).elim zero fun lt => more lt (min_starts h lt)

/-- A least number is zero, or zero is not enough for it. From this the numbers behind a known optimum turn out
to be positive. The goals that are left for the next such number: one if it is known to be positive, two if it
stands in the question `t`, where `split` allows a case more. -/
def starts? (g : MVarId) (t : Expr) (split : Bool) (normalize : Expr → M Simp.Result) : M (Option (List MVarId)) :=
  g.withContext do
  for (max,P,y,h) in (← get).optima.reverse do
    if max then continue
    let zero := (← normalize (P.beta #[mkNatLit 0])).expr
    if zero.isConstOf ``True || zero.isConstOf ``False then continue
    let lt := mkNatLT (mkNatLit 0) y
    let known ← normalize lt
    let no := mkNot (P.beta #[mkNatLit 0])
    if known.expr.isConstOf ``True then
      let m ← mkFreshExprSyntheticOpaqueMVar (← mkArrow no t)
      g.assign (mkAppN (mkConst ``from_start) #[P,y,t,h,← mkOfEqTrue (← known.getProof),m])
      return some [m.mvarId!]
    if known.expr.isConstOf ``False || !split || !y.occurs t then continue
    let a ← mkFreshExprSyntheticOpaqueMVar (← mkArrow (mkNatEq y (mkNatLit 0)) t)
    let b ← mkFreshExprSyntheticOpaqueMVar (← mkArrow lt (← mkArrow no t))
    g.assign (mkAppN (mkConst ``from_zero) #[P,y,t,h,a,b])
    return some [a.mvarId!,b.mvarId!]
  return none

end Hence.Core.Tactic.Optima
