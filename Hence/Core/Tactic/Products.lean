import Hence.Core.Tactic.Arith

/-!
The last attempt at a goal that no rule closes and no numbers refute: the solvers get it with its products, as a statement about
any numbers in the place of the other terms. They decide few products of few unknowns, such as what a share is worth after a
deposit, and give up on more. The statement goes the way of every other one, see Solver.lean.
-/
namespace Hence.Core.Tactic.Products
open Lean Meta

theorem quotient_low (a d : Nat) : d*(a/d) ≤ a := Nat.mul_div_le a d
theorem quotient_high (a d : Nat) : d = 0 ∨ a < d*(a/d) + d :=
  (Nat.eq_zero_or_pos d).imp_right fun h => by have := Nat.lt_mul_div_succ a h; rwa [Nat.mul_succ] at this
theorem remainder (a d : Nat) : a%d + d*(a/d) = a := Nat.mod_add_div a d

/-- The terms that the solvers cannot read, as unknowns. -/
partial def unknowns (e : Expr) (acc : Array Expr) : Array Expr :=
  if (lit? e).isSome then acc
  else match bin? e ``HAdd.hAdd <|> bin? e ``HSub.hSub <|> bin? e ``HMul.hMul with
    | some (a,b) => unknowns b (unknowns a acc)
    | none => match (bin? e ``HPow.hPow).filter fun (_,n) => (lit? n).any fun n => 0 < n && n ≤ 8 with
      | some (a,_) => unknowns a acc
      | none => match (bin? e ``HDiv.hDiv <|> bin? e ``HMod.hMod).filter fun (_,d) => (lit? d).any (0 < ·) with
        | some (a,_) => unknowns a acc
        | none => if acc.contains e then acc else acc.push e

/-- The same for a proposition about numbers, and nothing for any other. -/
partial def within (p : Expr) (acc : Array Expr) : Option (Array Expr) :=
  let two (a b : Expr) := do within b (← within a acc)
  match p with
  | .const ``True _ | .const ``False _ => some acc
  | .mdata _ a | .app (.const ``Not _) a => within a acc
  | .app (.app (.const ``And _) a) b | .app (.app (.const ``Or _) a) b | .app (.app (.const ``Iff _) a) b => two a b
  | .app (.app (.app (.const ``Ne _) (.const ``Nat _)) a) b => some (unknowns b (unknowns a acc))
  | .forallE _ a b _ => if b.hasLooseBVars then none else two a b
  | _ => do
    let (a,b) ← rel? p ``LE.le <|> rel? p ``LT.lt <|> eq? p
    some (unknowns b (unknowns a acc))

/-- Whether `g` follows from what its context says about numbers. If so, `g` has a proof. -/
def closes (g : MVarId) : MetaM Bool := g.withContext do
  let goal ← instantiateMVars (← g.getType)
  let some first := within goal #[] | return false
  let mut terms := first
  let mut facts := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || !(← isProp d.type) then continue
    let p ← instantiateMVars d.type
    if let some more := within p terms then
      terms := more
      facts := facts.push (d.toExpr,p)
  -- What defines the quotients by an unknown number, also of those inside them.
  let mut i := 0
  while h : i < terms.size do
    let t := terms[i]
    i := i+1
    let rules := if (bin? t ``HDiv.hDiv).isSome then [``quotient_low,``quotient_high] else if (bin? t ``HMod.hMod).isSome then [``remainder] else []
    let some (a,b) := bin? t ``HDiv.hDiv <|> bin? t ``HMod.hMod | continue
    for rule in rules do
      let f := mkApp2 (mkConst rule) a b
      let p ← inferType f
      if let some more := within p terms then
        terms := more
        facts := facts.push (f,p)
  if terms.any (·.hasLooseBVars) then return false
  -- Without a product of unknowns this was asked before.
  unless ((facts.map (·.2)).push goal).any fun p => (p.find? fun e => (bin? e ``HMul.hMul).any fun (a,b) => (lit? a).isNone && (lit? b).isNone).isSome do return false
  let names ← terms.mapM fun _ => return mkFVar (← mkFreshFVarId)
  let all := facts.foldr (fun (_,p) t => .forallE `h p t .default) goal
  let body := (all.replace fun e => (terms.findIdx? (· == e)).map (names[·]!)).abstract names
  let (.proved,some p) ← Solver.decide (terms.foldr (fun _ t => .forallE `v (mkConst ``Nat) t .default) body) true | return false
  g.assign (mkAppN p (terms ++ facts.map (·.1)))
  return true

end Hence.Core.Tactic.Products
