import Hence.Core.Tactic.Machine

/-!
Conditions of the solver loops. The constraint is `f.Below` for the coefficients in the hint.

* start of Newton: `Top f.Below x0 ∧ left f k K W x0 ≤ N+1`
* one round: `Top f.Below x' ∧ left f k K W x' < left f k K W x` from `Top f.Below x`
* start of a search: `Octave.Inv P E 0 E`, or `Halving.Inv P H 0 H`
* one round: `Octave.Inv P E lo' hi' ∧ clog (hi'-lo') < clog (hi-lo)` from `Octave.Inv P E lo hi`

The exit needs no rule here: an optimum is recognized from `Top` and the test of the loop.
-/
namespace Hence.Core.Tactic
open Lean Meta Math

/-- Proves the goals in turn. Facts from their contexts do not stay. -/
def solveAll (gs : List MVarId) (splits : Nat) : M (Option Open) := do
  let s ← get
  for g in gs do
    set s
    unless ← g.isAssigned do
      if let some o ← solve g splits then return some o
  set s
  return none

private def raw? (test : Expr → Bool) : M (Option (Expr × Expr)) := return (← get).raw.find? fun (p,_) => test p

/-- Evaluation by the kernel. -/
private def byKernel (g : MVarId) : MetaM Unit := do
  let some (_,_,_) := (← g.getType).eq? | throwError "unexpected side condition"
  g.assign (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))

private def shape (g : MVarId) (splits : Nat) : M (Option Open) := do
  let gs ← g.apply (mkConst ``Newton.Shape.mk)
  let mut rest := []
  for g in gs do
    let t ← instantiateMVars (← g.getType)
    match t with
    | .app (.app (.const ``And _) _) _ => g.assign (← mkDecideProof t)
    | _ => rest := rest ++ [g]
  solveAll rest splits

private def forms (g : MVarId) : MetaM Unit := do
  let (z,g) ← g.intro1P
  g.withContext do
    let some (a,_) := (← whnfR (← g.getType)).iff? | throwError "unexpected form"
    let _ := z
    g.assign (← mkAppM ``Iff.refl #[a])

/-- Powers of two by which the slope is divided inside the divisor of the step. -/
private def scales (e : Expr) : Array Nat := Id.run do
  let quotients (e : Expr) := (heads (fun e => (bin? e ``HDiv.hDiv).isSome) e).toArray.filterMap (bin? · ``HDiv.hDiv)
  let mut out := #[]
  for (_,d) in quotients e do
    if (lit? d).isSome then continue
    for (_,k) in quotients d do
      if let some n := lit? k then
        if n = 2^n.log2 && n > 1 && !out.contains n.log2 then out := out.push n.log2
  return out

/-- Splits the goal on `p`. Both cases have it among the facts. -/
private def byCases (g : MVarId) (p : Expr) (k : MVarId → M (Option Open)) : M (Option Open) := do
  let t ← g.getType
  let d := mkApp (mkConst ``Classical.propDecidable) p
  let yes ← mkFreshExprSyntheticOpaqueMVar (.forallE `h p t .default)
  let no ← mkFreshExprSyntheticOpaqueMVar (.forallE `h (mkNot p) t .default)
  g.assign (← mkAppOptM ``dite #[t,p,d,yes,no])
  let s ← get
  for side in [yes,no] do
    set s
    let (h,g) ← side.mvarId!.intro1P
    let o ← g.withContext do
      restrict (← instantiateMVars (← h.getType))
      let some g ← learn g (← h.getType) (.fvar h) | return none
      let some g ← refresh g | return none
      g.withContext (k g)
    if o.isSome then return o
  return none

/-- What one round of Newton knows before the shape of its update matters. -/
structure Round where
  form : Expr
  shape : Expr
  top : Expr
  out : Expr
  /-- Shift of the divisor before the quotient, if there is one. -/
  scale : Option Nat

/-- The state before the round, its shape, and the fact that it lies outside the constraint. The
size of the step is a new fact: it shows that the subtraction of the step does not wrap. -/
def roundFacts (g : MVarId) (P x' l : Expr) (splits : Nat) : M (Except Open (MVarId × Round)) := g.withContext do
  let_expr Newton.left f k K W x := l | return .error ⟨g,"round"⟩
  let some (_,top) ← raw? (fun p => p.isAppOfArity ``Top 2 && p.getArg! 0 == P && p.getArg! 1 == x)
    | return .error ⟨g,"no fact `Top` for the state before the round"⟩
  let z := Expr.bvar 0
  let below := mkApp2 (mkConst ``Convex.Below) f z
  let form ← mkFreshExprSyntheticOpaqueMVar (.forallE `x (mkConst ``Nat) (mkApp2 (mkConst ``Iff) (P.beta #[z]) below) .default)
  forms form.mvarId!
  let sh ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Newton.Shape) f k K W)
  if let some o ← shape sh.mvarId! splits then return .error o
  let out ← mkFreshExprSyntheticOpaqueMVar (mkNot (P.beta #[x]))
  if let some o ← solveAll [out.mvarId!] splits then return .error o
  let out ← mkExpectedTypeHint (← instantiateMVars out) (mkNot (mkApp P x))
  let nf := (← normalize x').expr
  let r : Round := ⟨← instantiateMVars form,← instantiateMVars sh,top,out,(scales nf)[0]?⟩
  let known := #[r.form,← mkAppM ``Newton.Shape.zero #[r.shape],out]
  let small ← match r.scale with
    | none => mkAppM ``Newton.step_le known
    | some s => mkAppM ``Newton.step_le_by (#[mkNatLit s] ++ known)
  let some g ← learn g (← inferType small) small | throwError "the step of a round contradicts the facts"
  let some g ← settle g 1 | throwError "the step of a round contradicts the facts"
  return .ok (g,r)

partial def newtonRound (g : MVarId) (r : Round) (splits : Nat) : M (Option Open) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let_expr And top _ := t | return some ⟨g,"round"⟩
  let_expr Top _ x' := top | return some ⟨g,"round"⟩
  let nf := (← normalize x').expr
  let choice := (heads (fun e => e.isAppOfArity ``ite 5) nf).toArray.map (·.getArg! 1)
  if splits > 0 then
    if let some c := choice.find? fun p => (condition? p).isNone then
      return ← byCases g c (newtonRound · r (splits-1))
  let zero ← mkAppM ``Newton.Shape.zero #[r.shape]
  let [form,sh,top,out,step] ← g.apply (mkConst ``Newton.top_round) | return some ⟨g,"round"⟩
  form.assign r.form
  sh.assign r.shape
  top.assign r.top
  out.assign r.out
  let rule := match r.scale with
    | none => mkConst ``Newton.round_exact'
    | some _ => mkConst ``Newton.round_by
  update step rule #[r.form,zero,r.out] splits
where
  /-- Applies a rule for the update. Its first premises are already proved. -/
  update (step : MVarId) (rule : Expr) (known : Array Expr) (splits : Nat) : M (Option Open) := do
    let mut rest := []
    let goals ← step.apply rule
    for g in goals do
      if (← g.getType).isConstOf ``Nat then g.assign (mkNatLit (r.scale.getD 0))
    for g in goals do
      if ← g.isAssigned then continue
      let t ← instantiateMVars (← g.getType)
      let mut done := false
      for h in known do
        unless done do
          if ← g.withContext <| withReducible (isDefEq t (← inferType h)) then
            g.assign h
            done := true
      unless done do rest := rest ++ [g]
    solveAll rest splits

/-- The search over exponents ends next to the greatest solution. -/
private def searchExit (g : MVarId) : M (Option MVarId) := g.withContext do
  let mut g := g
  for (p,h) in (← get).raw do
    if p.isAppOfArity ``Octave.Inv 4 then
      let last := mkNatEq (mkNatSub (p.getArg! 3) (p.getArg! 2)) (mkNatLit 1)
      let m ← mkFreshExprSyntheticOpaqueMVar last
      if ← quickly (return (← solve m.mvarId! 0).isNone) then
        let pf ← mkAppM ``Octave.exit #[h,← instantiateMVars m]
        let some g' ← learn g (← inferType pf) pf | return none
        g := g'
  return some g

def newtonStart (g : MVarId) (x0 : Expr) (splits : Nat) : M (Option Open) := do
  let some g ← searchExit g | return none
  g.withContext do
    let some (top,_) ← hi (← normalize x0).expr | return some ⟨g,"no upper bound for the start"⟩
    let mut rest := []
    let mut counts := []
    let mut sh := none
    for m in ← g.apply (mkConst ``Newton.top_half) do
      let t ← instantiateMVars (← m.getType)
      if t.isConstOf ``Nat then m.assign (mkNatLit (top.log2+1))
      else if t.isForall then forms m
      else if t.isAppOf ``Newton.Shape then sh := some m
      else if t.isAppOfArity ``Eq 3 then counts := m :: counts
      else rest := rest ++ [m]
    for m in counts do byKernel m
    if let some m := sh then
      if let some o ← shape m splits then return some o
    solveAll rest splits

/-- The loop rule for a goal, if one applies. -/
partial def loop? (g : MVarId) (splits : Nat) (round : Option Round := none) : M (Option (Option Open)) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  if t.isAppOfArity ``Octave.Inv 4 || t.isAppOfArity ``Halving.Inv 4 then
    let name := if t.isAppOf ``Octave.Inv then ``Octave.start else ``Halving.start
    return some (← solveAll (← g.apply (mkConst name)) splits)
  let_expr And a b := t | return none
  let isLoop (e : Expr) := e.isConstOf ``Top || e.isConstOf ``Octave.Inv || e.isConstOf ``Halving.Inv
  -- The step of a Newton round also bounds the other parts of the invariant.
  if round.isNone then
    if let some c := t.find? fun e => (e.isAppOfArity ``And 2) && (e.getArg! 0).isAppOfArity ``Top 2 &&
        ((rel? (e.getArg! 1) ``LT.lt).any (·.2.isAppOfArity ``Newton.left 5)) then
      let some (_,l) := rel? (c.getArg! 1) ``LT.lt | return none
      match ← roundFacts g ((c.getArg! 0).getArg! 0) ((c.getArg! 0).getArg! 1) l splits with
      | .error o => return some (some o)
      | .ok (g,r) => return ← loop? g splits (some r)
  unless isLoop a.getAppFn do
    if (a.find? isLoop).isNone then return none
    let [x,y] ← g.apply (mkConst ``And.intro) | return none
    let s ← get
    for m in [x,y] do
      set s
      let r ← match ← loop? m splits round with
        | some r => pure r
        | none => solve m splits
      if r.isSome then return some r
    return some none
  for (inv,rule) in [(``Octave.Inv,``Octave.round'),(``Halving.Inv,``Halving.round')] do
    if a.isAppOfArity inv 4 then
      let some (_,w) := rel? b ``LT.lt | return none
      let some (_,h) ← raw? (fun p => p.isAppOfArity inv 4 && p.getArg! 0 == a.getArg! 0 &&
          (w.find? (· == p.getArg! 2)).isSome && (w.find? (· == p.getArg! 3)).isSome)
        | return some (some ⟨g,"no invariant for the state before the round"⟩)
      let some rest ← applyTo g rule h | return some (some ⟨g,"the invariant does not match"⟩)
      return some (← solveAll rest splits)
  if a.isAppOfArity ``Top 2 then
    if let some r := round then return some (← newtonRound g r splits)
    let some (l,_) := rel? b ``LE.le | return none
    unless l.isAppOfArity ``Newton.left 5 do return none
    return some (← newtonStart g (l.getArg! 4) splits)
  return none

/-! ### The tactic -/

/-- Proves the goal from the local context, or returns what stays open. -/
def prove (g : MVarId) (splits : Nat := 3) : MetaM (Option Open) :=
  withOptions (exponentiation.threshold.set · 4096) <| g.withContext do
    let mut hyps := #[]
    for d in ← getLCtx do
      unless d.isImplementationDetail do
        if ← isProp d.type then hyps := hyps.push (← instantiateMVars d.type,d.toExpr)
    let run : M (Option Open) := do
      let p ← Refute.setup (hyps.map (·.1)) (mkConst ``False)
      unless p.loose do modify ({· with problem := some p, models := p.raised (p.models 6 200)})
      let some g ← learnAll g hyps | return none
      let some g' ← settle g | return none
      if let some r ← loop? g' splits then return r
      solve g' splits
    run.run' {}

end Hence.Core.Tactic
