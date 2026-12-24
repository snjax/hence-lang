import Hence.Core.Tactic.Optima
import Hence.Core.Tactic.Levels

/-! Which numbers have to be zero together.

The smallest solution is zero as soon as zero is a solution. Whether it is one often shows as soon as
another number is zero: without one of its balances a pool has the level zero. Read backwards, an optimum
other than zero says that the balances are positive. Only the rules for zero are used, so a step costs little. -/
namespace Hence.Core.Tactic.Optima
open Lean Meta

/-- What the context says about numbers that are zero. -/
private structure Zeros where
  /-- Numbers that are not zero, with proofs of `¬ a = 0`. -/
  positive : Array (Expr × Expr) := #[]
  zero : Array (Expr × Expr) := #[]
  equations : Array (Expr × Expr × Expr) := #[]
  /-- Smallest solutions with their property. -/
  least : Array (Expr × Expr × Expr) := #[]

private def readZeros : MetaM Zeros := do
  let mut s : Zeros := {}
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    let h := d.toExpr
    if let .app (.app (.const ``Math.IsMin _) P) y := t then s := {s with least := s.least.push (y,P,h)}
    else if let some (_,a,b) := t.eq? then
      if lit? b == some 0 then s := {s with zero := s.zero.push (a,h)}
      else if a.isFVar && (← inferType a).isConstOf ``Nat then s := {s with equations := s.equations.push (a,b,h)}
    else if let some (_,a,b) := t.not?.bind (·.eq?) then
      if lit? b == some 0 then s := {s with positive := s.positive.push (a,h)}
    else if let some (a,b) := rel? t ``LT.lt then
      if lit? a == some 0 then s := {s with positive := s.positive.push (b,← mkAppM ``Nat.ne_of_gt #[h])}
  return s

private def zeroRules : List Name := [``Nat.mul_zero,``Nat.zero_mul,``Nat.add_zero,``Nat.zero_add,``Nat.zero_div,
  ``Nat.zero_sub,``Nat.sub_self,``Nat.zero_le,``Nat.le_refl,``true_and,``and_true,``ite_self]

private def simplified (zero : Array (Expr × Expr)) (e : Expr) : MetaM Simp.Result := do
  let mut thms : SimpTheorems := {}
  for n in zeroRules do thms ← thms.addConst n
  for (_,h) in zero, i in [0:zero.size] do thms ← thms.add (.other (.num `zero i)) #[] h
  let ctx ← Simp.mkContext (config := {implicitDefEqProofs := false}) (simpTheorems := #[thms])
    (congrTheorems := ← getSimpCongrTheorems)
  return (← simp e ctx #[← Simp.getSimprocs]).1

/-- A proof of `False` from the numbers that are zero and those that are not. `prove` gets what remains of the
property of an optimum. -/
private def clash (s : Zeros) (prove : Expr → MetaM (Option Expr)) : MetaM (Option Expr) := do
  let mut zero := s.zero
  for _ in [0:8] do
    for (a,h) in zero do
      for (b,g) in s.positive do
        if a == b then return some (mkApp g h)
    let known := zero
    let new := fun (y : Expr) => !known.any (·.1 == y)
    for (y,P,h) in s.least do
      unless new y do continue
      let p := P.beta #[mkNatLit 0]
      let r ← simplified zero p
      let holds ← if r.expr.isConstOf ``True then some <$> mkOfEqTrue (← r.getProof)
        -- its conditions on other numbers
        else if r.expr.hasAnyFVar fun v => known.any fun (a,_) => a == .fvar v then pure none
        else match ← prove r.expr with
          | some e => some <$> mkEqMPR (← r.getProof) e
          | none => pure none
      if let some e := holds then
        zero := zero.push (y,← mkAppM ``Nat.eq_zero_of_le_zero #[← mkAppM ``min_le #[h,e]])
    for (y,e,h) in s.equations do
      unless new y do continue
      let r ← simplified zero e
      if lit? r.expr == some 0 then
        zero := zero.push (y,← mkEqTrans h (← r.getProof))
    if zero.size == known.size then return none
  return none

/-- Proves `0 < x`, `¬ x = 0`, `x = 0` or `False` if otherwise some number would be zero and not zero. -/
def vanish (g : MVarId) (prove : MVarId → MetaM Bool) : MetaM Bool := g.withContext do
  let s ← readZeros
  if s.least.isEmpty then return false
  let t ← instantiateMVars (← g.getType)
  let saved ← saveState
  let ask := fun (p : Expr) => do
    let m ← mkFreshExprSyntheticOpaqueMVar p
    if ← prove m.mvarId! then some <$> instantiateMVars m else pure none
  let zeroOf := fun (x : Expr) => mkNatEq x (mkNatLit 0)
  let run : MetaM Bool := do
    if t.isConstOf ``False then
      let some e ← clash s ask | return false
      g.assign e
      return true
    let positive := match rel? t ``LT.lt with
      | some (a,x) => if lit? a == some 0 then some x else none
      | none => match t.not?.bind (·.eq?) with
        | some (_,x,b) => if lit? b == some 0 then some x else none
        | none => none
    if let some x := positive then
      let e? ← withLocalDeclD `h (zeroOf x) fun h => do
        let some e ← clash {s with zero := s.zero.push (x,h)} ask | return none
        return some (← mkLambdaFVars #[h] e)
      let some e := e? | return false
      g.assign (← if t.not?.isSome then pure e else mkAppM ``Nat.pos_of_ne_zero #[e])
      return true
    let some (_,x,b) := t.eq? | return false
    unless lit? b == some 0 do return false
    let e? ← withLocalDeclD `h (mkNot (zeroOf x)) fun h => do
      let some e ← clash {s with positive := s.positive.push (x,h)} ask | return none
      return some (← mkLambdaFVars #[h] e)
    let some e := e? | return false
    g.assign (← mkAppM ``Decidable.byContradiction #[e])
    return true
  let ok ← try run catch e => if e.isInterrupt then throw e else pure false
  unless ok do saved.restore
  return ok

/-- The numbers of a property that stand in it on their own, and entries of tables. -/
private def inside (P : Expr) : MetaM (Array Expr) := do
  let hits ← IO.mkRef #[]
  let single (e : Expr) : MetaM Bool := do
    if e.hasLooseBVars || (lit? e).isSome then return false
    unless e.isFVar || e.isApp && e.getAppFn.isFVar do return false
    return (← inferType e).isConstOf ``Nat
  P.forEach' fun e => do
    if ← single e then
      hits.modify fun hits => if hits.contains e then hits else hits.push e
      return false
    return true
  hits.get

/-- Proves a statement about numbers part by part, with a linear solver and the facts about the same variables. -/
private partial def simply (p : Expr) : MetaM (Option Expr) := do
  if let .app (.app (.const ``And _) a) b := p then
    let some h ← simply a | return none
    let some h' ← simply b | return none
    return some (mkApp4 (mkConst ``And.intro) a b h h')
  let ask (p : Expr) : MetaM (Option Expr) := do omega? (← factsAbout p) p
  match rel? p ``LE.le with
  | some (a,b) => below ask a b
  | none => ask p

/-- Adds which numbers are positive because an optimum is not zero, and which optimum is at most another one
that its property mentions, because that one has the property. -/
def relations (g : MVarId) (prove : MVarId → MetaM Bool) : MetaM MVarId := g.withContext do
  let s ← readZeros
  let mut g := g
  let mut done := s.positive.map (·.1)
  for (y,P,_) in s.least do
    unless s.positive.any (·.1 == y) do continue
    for x in ← inside P do
      if done.contains x then continue
      done := done.push x
      let p := mkNatLT (mkNatLit 0) x
      let m ← mkFreshExprSyntheticOpaqueMVar p
      if ← vanish m.mvarId! prove then
        let (_,g') ← (← g.assert `positive p (← instantiateMVars m)).intro1P
        g := g'
  for (y,P,h) in s.least do
    for (x,_,_) in s.least do
      if x == y || (P.find? (· == x)).isNone then continue
      let some p ← simply (P.beta #[x]) | continue
      let (_,g') ← (← g.assert `order (mkNatLE y x) (← mkAppM ``min_le #[h,p])).intro1P
      g := g'
  return g

end Hence.Core.Tactic.Optima
