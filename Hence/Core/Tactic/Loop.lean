import Hence.Core.Tactic.Root
import Hence.Core.Tactic.Round
import Hence.Core.Tactic.Whole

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

private def raw? (test : Expr → Bool) : M (Option (Expr × Expr)) := return (← get).raw.find? fun (p,_) => test p

/-- Evaluation by the kernel. -/
private def byKernel (g : MVarId) : MetaM Unit := do
  let some (_,a,b) := (← instantiateMVars (← g.getType)).eq? | throwError "unexpected side condition"
  unless Kernel.isDefEqGuarded (← getEnv) (← getLCtx) a b do throwError "the condition is false"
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

/-- Powers of two by which the slope is divided inside the divisor of the step. Of a slope that is a number, only the
value `slope/2^s+1` is left there. -/
private def scales (e : Expr) (slope : Option Nat := none) : Array Nat := Id.run do
  let quotients (e : Expr) := (heads (fun e => (bin? e ``HDiv.hDiv).isSome) e).toArray.filterMap (bin? · ``HDiv.hDiv)
  let mut out := #[]
  for (_,d) in quotients e do
    if let some n := lit? d then
      if let some m := slope then
        if n != m then
          if let some s := (List.range 512).find? fun s => 0 < s && m/2^s + 1 = n then
            if !out.contains s then out := out.push s
      continue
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
  let slope := lit? (← normalize (mkApp2 (mkConst ``Convex.slope) f x)).expr
  let r : Round := ⟨← instantiateMVars form,← instantiateMVars sh,top,out,(scales nf slope)[0]?⟩
  let known := #[r.form,← mkAppM ``Newton.Shape.zero #[r.shape],out]
  let small ← match r.scale with
    | none => mkAppM ``Newton.step_le known
    | some s => mkAppM ``Newton.step_le_by (#[mkNatLit s] ++ known)
  let n ← normalize (← instantiateMVars (← inferType small))
  let mut fact := n.expr
  let mut small ← n.mkCast small
  -- The step of the specification in the form that the code has for it.
  for _ in [0:4] do
    let some (new,h) ← aligned fact | break
    small ← mkEqMP h small
    fact := new
  let some g ← learn g fact small | throwError "the step of a round contradicts the facts"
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

/-- The search over exponents ends next to the greatest solution. The flag tells if there was one. -/
private def searchExit (g : MVarId) : M (Option (MVarId × Bool)) := do
  let mut g := g
  let mut found := false
  for (p,h) in (← get).raw do
    if p.isAppOfArity ``Octave.Inv 4 then
      -- One exit adds facts, and the question about the next has to know them.
      let next ← g.withContext do
        let last := mkNatEq (mkNatSub (p.getArg! 3) (p.getArg! 2)) (mkNatLit 1)
        let m ← mkFreshExprSyntheticOpaqueMVar last
        unless ← quickly (return (← solve m.mvarId! 0).isNone) do return some none
        let pf ← mkAppM ``Octave.exit #[h,← instantiateMVars m]
        let some g' ← learn g (← inferType pf) pf | return none
        return some (some g')
      match next with
      | none => return none
      | some none => pure ()
      | some (some g') => g := g'; found := true
  return some (g,found)

/-- The loops for powers that are over. A counter may turn out to be zero after the invariant is known. -/
private def powerExits (g : MVarId) : M (Option MVarId) := do
  let mut g := g
  for (p,h) in (← get).raw do
    let next ← g.withContext do
      let some e ← powerExit? p h | return some g
      learn g (← inferType e) e
    let some g' := next | return none
    g := g'
  return some g

/-- Literals by which the code divides `x`: at `x/c` it may have tested the constraint. -/
private def tested (x : Expr) : M (Array Nat) := do
  let form ← normalize x
  let mut out := #[]
  let mut seen : ExprSet := {}
  let st ← get
  for p in st.raw.map (·.1) ++ st.eqs.map (·.2.1) do
    let mut todo := [← instantiateMVars p]
    while !todo.isEmpty do
      let e := todo.head!
      todo := todo.tail!
      if e.hasLooseBVars || seen.contains e then continue
      seen := seen.insert e
      let quotient := match bin? e ``HDiv.hDiv, bin? e ``HShiftRight.hShiftRight with
        | some (a,b), _ => (lit? b).map ((a,·))
        | _, some (a,b) => (lit? b).bind fun k => if k < 64 then some (a,2^k) else none
        | _, _ => none
      if let some (a,c) := quotient then
        if 1 < c && c < 2^64 && !out.contains c then
          if a == x || (← normalize a).expr == form.expr then out := out.push c
      match e with
      | .app f a => todo := f :: a :: todo
      | _ => pure ()
  return out

/-- The start of a Newton loop. It fails the constraint, and `x0/c` satisfies it for some literal
`c`: two after a search, the tested one for a guess, and a bound of `x0` if only `0` is known. -/
def newtonStart (g : MVarId) (x0 : Expr) (splits : Nat) : M (Option Open) := do
  let some (g,searched) ← searchExit g | return none
  g.withContext do
    let some (top,_) ← hi (← normalize x0).expr | return some ⟨g,"no upper bound for the start"⟩
    let bits := top.log2+1
    let near ← tested x0
    let options := if searched then #[2] else near.push (2^bits)
    let saved ← get
    let before ← Meta.saveState
    let mut first := none
    for c in options do
      set saved
      Meta.SavedState.restore before
      let mut rest := []
      let mut counts := []
      let mut sh := none
      let goals ← g.apply (mkConst ``Newton.top_near)
      -- The premise `0 < c` tells which of the two numbers is `c`.
      for m in goals do
        if let some (_,v) := rel? (← instantiateMVars (← m.getType)) ``LT.lt then
          if v.isMVar then v.mvarId!.assign (mkNatLit c)
      for m in goals do
        if ← m.isAssigned then continue
        let t ← instantiateMVars (← m.getType)
        if t.isConstOf ``Nat then m.assign (mkNatLit bits)
        else if t.isForall then forms m
        else if t.isAppOf ``Newton.Shape then sh := some m
        else if t.isAppOfArity ``Eq 3 then counts := m :: counts
        else rest := rest ++ [m]
      let r ← try
          for m in counts do byKernel m
          match sh with
          | some m => match ← shape m splits with
            | some o => pure (some o)
            | none => solveAll rest splits
          | none => solveAll rest splits
        catch _ => pure (some ⟨g,"the number of rounds is too small for this start"⟩)
      let some o := r | return none
      -- The open goal exists only in the state in which it was found.
      if first.isNone then first := some (o,← get,← Meta.saveState)
    let some (o,s,m) := first | return none
    set s
    m.restore
    return some o

/-- One factor more. The new product is at most the result, which shows that it does not wrap. -/
def powerRound (g : MVarId) (p h : Expr) (rule : Name) (splits : Nat) : M (Option Open) := do
  let more ← g.withContext <| mkFreshExprSyntheticOpaqueMVar (mkNot (mkNatEq (p.getArg! 3) (mkNatLit 0)))
  if let some o ← solveAll [more.mvarId!] splits then return some o
  let fits ← g.withContext <| mkAppM ``Power.fits #[h,← instantiateMVars more]
  let some g ← learn g (← g.withContext <| inferType fits) fits | return none
  let some g ← settle g 1 | return none
  let some rest ← applyTo g rule h | return some ⟨g,"the invariant does not match"⟩
  solveAll rest splits

/-- The loop rule for a goal, if one applies. -/
partial def loop? (g : MVarId) (splits : Nat) (round : Option Round := none) : M (Option (Option Open)) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  if isLoopLaw t then
    if t.isAppOf ``Halving.Inv then
      if let some r ← quadratic? g splits then return some r
      for (p,h) in (← get).raw do
        let_expr Top Q y := p | continue
        unless y == t.getArg! 2 do continue
        if let some goals ← Slope.top? g Q h then return some (← solveAll goals splits)
    let starts := [(``Octave.Inv,``Octave.start),(``Halving.Inv,``Halving.start),(``Power.Inv,``Power.start'),
      (``Power.Capped,``Power.capped_start'),(``Division.Inv,``Division.start')]
    let some name := starts.lookup t.getAppFn.constName! | return none
    -- a search that starts between the ends of a tested interval, not at zero
    let name := if name == ``Halving.start && lit? (t.getArg! 2) != some 0 then ``Halving.start_at else name
    return some (← solveAll (← g.apply (mkConst name)) splits)
  -- the halvings that are left, in a loop without a solver
  if let some (x,y) := rel? t ``LT.lt then if x.isAppOfArity ``clog 1 && y.isAppOfArity ``clog 1 then
    return some (← solveAll (← g.apply (mkApp2 (mkConst ``clog_half) x.appArg! y.appArg!)) splits)
  if let some (x,n) := rel? t ``LE.le then if x.isAppOfArity ``clog 1 then
    return some (← solveAll (← g.apply (mkApp2 (mkConst ``clog_of) x.appArg! n)) splits)
  for (kind,max) in [(``Math.IsMax,true),(``Math.IsMin,false)] do
    if t.isAppOfArity kind 2 then
      return if ← greatest? g max (t.getArg! 0) (t.getArg! 1) splits then some none else none
  let_expr And a b := t | return none
  -- The step of a Newton round also bounds the other parts of the invariant.
  if round.isNone then
    if let some c := t.find? fun e => (e.isAppOfArity ``And 2) && (e.getArg! 0).isAppOfArity ``Top 2 &&
        ((rel? (e.getArg! 1) ``LT.lt).any (·.2.isAppOfArity ``Newton.left 5)) then
      let some (_,l) := rel? (c.getArg! 1) ``LT.lt | return none
      match ← roundFacts g ((c.getArg! 0).getArg! 0) ((c.getArg! 0).getArg! 1) l splits with
      | .error o => return some (some o)
      | .ok (g,r) => return ← loop? g splits (some r)
  unless a.isAppOf ``Top || isLoopLaw a do
    unless aboutLoop a do return none
    let [x,y] ← g.apply (mkConst ``And.intro) | return none
    let s ← get
    for m in [x,y] do
      set s
      let r ← match ← loop? m splits round with
        | some r => pure r
        | none => solve m splits
      if r.isSome then return some r
    return some none
  -- the first arrival, with a number of rounds that depends on the input
  if isLoopLaw a then if let some (r,_) := rel? b ``LE.le then
    let [x,y] ← g.apply (mkConst ``And.intro) | return none
    let y ← if r.isAppOfArity ``clog 1 then do
        let [y] ← y.apply (mkApp2 (mkConst ``clog_of) (r.getArg! 0) (b.getArg! 3)) | return none
        pure y
      else pure y
    let s ← get
    if let some r ← loop? x splits then if r.isSome then return some r
    set s
    if r.isAppOfArity ``Division.left 2 then return some (← divisionStart y splits)
    return some (← solve y splits)
  -- `own` are the arguments that the measure mentions
  for (inv,rule,own) in [(``Octave.Inv,``Octave.round',[2,3]),(``Halving.Inv,``Halving.round',[2,3]),
      (``Power.Inv,``Power.round',[3]),(``Power.Capped,``Power.capped_round',[5]),(``Division.Inv,``Division.round',[3])] do
    if a.isAppOf inv then
      let some (_,w) := rel? b ``LT.lt | return none
      let some (p,h) ← raw? (fun p => p.isAppOf inv && p.getArg! 0 == a.getArg! 0 && p.getArg! 1 == a.getArg! 1 &&
          own.all fun i => (w.find? (· == p.getArg! i)).isSome)
        | return some (some ⟨g,"no invariant for the state before the round"⟩)
      if inv == ``Power.Inv then return some (← powerRound g p h rule splits)
      if inv == ``Division.Inv then return some (some ⟨g,"no rule for a round of a long division"⟩)
      let some rest ← applyTo g rule h | return some (some ⟨g,"the invariant does not match"⟩)
      return some (← solveAll rest splits)
  if a.isAppOfArity ``Top 2 then
    if let some r := round then return some (← newtonRound g r splits)
    let some (l,_) := rel? b ``LE.le | return none
    unless l.isAppOfArity ``Newton.left 5 do return none
    return some (← newtonStart g (l.getArg! 4) splits)
  return none

/-! ### The tactic -/

private def variables (e : Expr) : Array FVarId := (collectFVars {} e).fvarIds

/-- The variables that a loop invariant is about. -/
def loopVariables (p : Expr) : Array FVarId := Id.run do
  let mut out := #[]
  let mut todo := [p]
  while !todo.isEmpty do
    let e := todo.head!
    todo := todo.tail!
    if e.isAppOfArity ``And 2 then todo := e.getArg! 0 :: e.getArg! 1 :: todo
    else if e.isAppOfArity ``Top 2 then out := out ++ variables (e.getArg! 1)
    else if isLoopLaw e then
      for x in e.getAppArgs.extract 2 e.getAppNumArgs do out := out ++ variables x
  return out

/-- The facts that a goal depends on, or `none` if all of them may matter. A path can hold long
computations that end in a condition and are not used later, such as the test of a rejected guess.
Such a condition is left out if the goal is about the variables of a loop and the condition does not
depend on any of them: it speaks about values from before the loop. -/
def slice (hyps : Array (Expr × Expr)) (goal : Expr) : Option (Array (Expr × Expr)) := Id.run do
  let mut defs : VarMap (Array FVarId) := {}
  let mut defines : Ordered.Set Nat := {}
  for (v,i) in definitions (hyps.map (·.1)) do
    if let some (_,t) := eq? hyps[i]!.1 then
      defs := defs.insert v (variables t)
      defines := defines.insert i
  -- All variables behind some variables, and those without a definition among them.
  let cone (from_ : Array FVarId) (known : VarSet := {}) : VarSet := Id.run do
    let mut seen := known
    let mut todo := from_.toList
    while !todo.isEmpty do
      let v := todo.head!
      todo := todo.tail!
      if seen.contains v then continue
      seen := seen.insert v
      todo := (defs.getD v #[]).toList ++ todo
    return seen
  let mut used := cone (variables goal)
  let state := (hyps.flatMap fun (p,_) => loopVariables p).filter used.contains
  if state.isEmpty then return none
  let mut kept : Ordered.Set Nat := {}
  for ((p,_),i) in hyps.zipIdx do
    if defines.contains i then continue
    let behind := cone (variables p)
    let own := behind.toList.filter fun v => defs.contains v && !used.contains v
    if own.length ≤ 8 || state.any behind.contains then
      kept := kept.insert i
      used := cone (variables p) used
  let out := hyps.zipIdx.filterMap fun ((p,h),i) =>
    let keep := if defines.contains i then (eq? p).any fun (v,_) => v.isFVar && used.contains v.fvarId! else kept.contains i
    if keep then some (p,h) else none
  return if out.size + 8 ≤ hyps.size then some out else none

/-- The choices `if p then a else b` that are factors of a product or divisors. -/
def factors (e : Expr) : Array Expr := Id.run do
  let choice (e : Expr) := e.isAppOfArity ``ite 5 && (e.getArg! 0).isConstOf ``Nat && e.hasFVar && !e.hasLooseBVars
  let rec go (e : Expr) (acc : ExprSet × Array Expr) : ExprSet × Array Expr :=
    if acc.1.contains e then acc else
    let acc := (acc.1.insert e,acc.2)
    let own := match bin? e ``HMul.hMul, bin? e ``HDiv.hDiv <|> bin? e ``HMod.hMod with
      | some (a,b), _ => #[a,b]
      | _, some (_,d) => #[d]
      | _, _ => #[]
    let acc := own.foldl (init := acc) fun acc x => if choice x && !acc.2.contains x then (acc.1,acc.2.push x) else acc
    match e with
    | .app f a => go a (go f acc)
    | .lam _ d b _ | .forallE _ d b _ => go b (go d acc)
    | .mdata _ a => go a acc
    | _ => acc
  return (go e ({},#[])).2

/-- The condition of a choice between terms that depend on a bound variable. Such a choice is no number. -/
private def openChoice? (e : Expr) : Option Expr :=
  (e.find? fun e => e.isAppOfArity ``ite 5 && e.hasLooseBVars && !(e.getArg! 1).hasLooseBVars).map (·.getArg! 1)

/-- Distinguishes the cases of those conditions before `k`. -/
private partial def splitChoices (g : MVarId) (fuel : Nat) (k : MVarId → M (Option Open)) : M (Option Open) := g.withContext do
  if fuel = 0 then return ← k g
  let goal ← instantiateMVars (← g.getType)
  let r ← normalize goal
  let some p := openChoice? r.expr | return ← k g
  byCases (← applySimpResultToTarget g goal r) p (splitChoices · (fuel-1) k)

/-- The goal with a number in place of every choice that is a factor or a divisor in it and that a fact mentions as
well. Of such a number only the bounds and those facts are known. Products of a choice and quotients by one would otherwise
be taken apart into its cases again and again, although both sides only need that it is the same number. -/
private def choices (g : MVarId) (hyps : Array (Expr × Expr)) : M (Option MVarId) := g.withContext do
  let goal ← instantiateMVars (← g.getType)
  let r ← normalize goal
  let mut es := factors r.expr
  if es.isEmpty then return none
  -- the facts in the same normal form: what was learned from them, and the result of a solver
  let mut known := #[]
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      if ← isFact d.type then known := known.push (← instantiateMVars d.type)
  let mut found := #[]
  for (p,h) in (← get).raw do
    let r ← normalize p
    found := found.push (r.expr,← r.mkCast h)
  let mentions (e p : Expr) := (p.find? (· == e)).isSome
  es := es.filter fun e => known.any (mentions e) || found.any (mentions e ·.1)
  -- a choice inside of another one goes with it
  es := es.filter fun e => !es.any fun x => x != e && mentions e x
  if es.isEmpty then return none
  let mut g ← applySimpResultToTarget g goal r
  for (p,h) in found do g := (← g.note `found h p).2
  for e in es do
    let (l,p) ← lo e
    if 0 < l then g := (← g.note `size p (mkNatLE (mkNatLit l) e)).2
    else if let some p ← proveLe (mkNatLit 1) e then g := (← g.note `size p (mkNatLE (mkNatLit 1) e)).2
    if let some (n,p) ← hi e then g := (← g.note `size p (mkNatLE e (mkNatLit n))).2
  g.withContext do
    let mut own := #[]
    for d in ← getLCtx do
      unless d.isImplementationDetail do
        if ← isFact d.type then
          if es.any (mentions · (← instantiateMVars d.type)) then own := own.push d.fvarId
    let (_,_,g) ← g.generalizeHyp (es.map fun e => {expr := e, xName? := `choice}) own
    g.withContext do
      -- What was learned from a fact is there. In its old spelling it would bring the cases back.
      let mut old := hyps.filterMap (·.2.fvarId?)
      for d in ← getLCtx do
        unless d.isImplementationDetail do
          if ← isFact d.type then
            if !(factors (← instantiateMVars d.type)).isEmpty then old := old.push d.fvarId
      return some (← clearAll g old)

/-- A proof that `e` is at most one, if `e` is the value of a test or of several joined ones. -/
private partial def bit? (e : Expr) : MetaM (Option Expr) := do
  if e.isAppOfArity ``ite 5 then
    unless (e.getArg! 0).isConstOf ``Nat && lit? (e.getArg! 3) == some 1 && lit? (e.getArg! 4) == some 0 do return none
    return some (mkApp2 (mkConst ``Math.bit_ite) (e.getArg! 1) (e.getArg! 2))
  for (op,rule) in [(``HAnd.hAnd,``Math.bit_and),(``HOr.hOr,``Math.bit_or)] do
    if let some (a,b) := bin? e op then
      let some h ← bit? a | return none
      let some k ← bit? b | return none
      return some (mkAppN (mkConst rule) #[a,b,h,k])
  return none

/-- The tests that facts calculate with: a number moves by the value of the test, or two values are compared. If the goal
depends on such values, the others are left out, such as those of the comparisons that find the size of a number. -/
private def values (facts : Array Expr) (goal : Expr) : MetaM (Array (Expr × Expr)) := do
  let found ← IO.mkRef (#[] : Array Expr)
  for p in facts do
    p.forEach fun e => do
      for op in [``HAdd.hAdd,``HShiftLeft.hShiftLeft,``HXor.hXor] do
        if let some (a,b) := bin? e op then
          for x in [a,b] do
            if !x.hasLooseBVars && !(← found.get).contains x then found.modify (·.push x)
  let all ← (← found.get).filterMapM fun e => return (← bit? e).map (e,·)
  let mut near := all.filter (·.1.occurs goal)
  if near.isEmpty then return all
  let pairs ← IO.mkRef (#[] : Array (Expr × Expr))
  for p in facts do p.forEach fun e => do if let some q := bin? e ``HXor.hXor then pairs.modify (·.push q)
  for (a,b) in ← pairs.get do
    for (a,b) in [(a,b),(b,a)] do
      if near.any (·.1 == a) && !near.any (·.1 == b) then near := near ++ all.filter (·.1 == b)
  return near

/-- Goes on with the value 0 and with the value 1 of these tests in place of them, in the facts and in the goal. -/
private partial def valued (g : MVarId) (hyps : Array (Expr × Expr)) (tests : List (Expr × Expr))
    (k : MVarId → Array (Expr × Expr) → MetaM (Option Open)) : MetaM (Option Open) := g.withContext do
  let (e,small) :: rest := tests | return ← k g hyps
  let t ← g.getType
  let sides ← [0,1].mapM fun (n : Nat) => return (mkNatEq e (mkNatLit n),← mkFreshExprSyntheticOpaqueMVar (.forallE `h (mkNatEq e (mkNatLit n)) t .default))
  let [(p,no),(q,yes)] := sides | return some ⟨g,"the value of a test"⟩
  g.assign (mkAppN (mkConst ``Or.elim) #[p,q,t,mkApp2 (mkConst ``Math.bit_cases) e small,no,yes])
  -- the same term and no other: whether two tests are equal by definition can take too long with large numbers
  let mark ← mkFreshFVarId
  let without (p : Expr) := (p.replace fun x => if x == e then some (.fvar mark) else none).abstract #[.fvar mark]
  for (_,side) in sides do
    let (h,g) ← side.mvarId!.intro1P
    let g ← g.withContext do
      let body := without (← instantiateMVars (← g.getType))
      if !body.hasLooseBVars then return g
      g.replaceTargetEq (body.instantiate1 (← inferType (.fvar h)).appArg!)
        (← mkCongrArg (.lam `y Nat.mkType body .default) (.fvar h))
    let o ← g.withContext do
      let mut new := #[(← h.getType,Expr.fvar h)]
      for (p,proof) in hyps do
        let body := without p
        if body.hasLooseBVars then
          let cast ← mkCongrArg (.lam `y Nat.mkType body .default) (.fvar h)
          let now := body.instantiate1 (← inferType (.fvar h)).appArg!
          new := new.push (now,mkAppN (mkConst ``Eq.mp [levelZero]) #[p,now,cast,proof])
        else new := new.push (p,proof)
      valued g new rest k
    if o.isSome then return o
  return none

theorem part_le {a b d : Nat} (h : b ≤ d) : a*b/d ≤ a := by
  rcases Nat.eq_zero_or_pos d with rfl | pos
  · simp
  · exact Nat.div_le_of_le_mul (Nat.mul_comm d a ▸ Nat.mul_le_mul_left a h)
theorem part_le' {a b d : Nat} (h : b ≤ d) : b*a/d ≤ a := Nat.mul_comm a b ▸ part_le h

/-- Whether the facts divide a product by a number, or a word that one of them says to be a product. Without that,
`withParts` finds nothing, and all facts would be learned again in vain. -/
private def hasParts (facts : Array Expr) : Bool :=
  let product := fun (e : Expr) =>
    let e := match bin? e ``HMod.hMod with
      | some (n,m) => if (lit? m).isSome then n else e
      | none => e
    (bin? e ``HMul.hMul).isSome
  let words := facts.filterMap fun p => do
    let (x,t) ← eq? p
    if x.isFVar && product t then some x else if t.isFVar && product x then some t else none
  facts.any fun p => (p.find? fun e => (bin? e ``HDiv.hDiv).any fun (n,d) =>
    (lit? d).isSome && (product n || words.contains n)).isSome

/-- What a fee leaves of an amount is at most the amount. The rules for products compare unknowns, so each such part gets
a name of which only this is known. `next` proves the goal in that form. -/
private def withParts (g : MVarId) (next : MVarId → MetaM (Option Open)) : M (Option Open) := g.withContext do
  let r ← normalize (← instantiateMVars (← g.getType))
  let g ← g.replaceTargetEq r.expr (← r.getProof)
  let facts ← (← get).facts.mapM fun h => do return ((← instantiateMVars (← (inferType h : MetaM Expr))),h)
  let hits ← IO.mkRef (#[] : Array Expr)
  for t in (facts.map (·.1)).push r.expr do
    t.forEach fun e => do
      if !e.hasLooseBVars && (bin? e ``HDiv.hDiv).any fun (n,d) => (lit? d).isSome && (bin? n ``HMul.hMul).isSome then
        unless (← hits.get).contains e do hits.modify (·.push e)
  let mut parts := #[]
  for e in (← hits.get).toList.take 6 do
    let some (n,d) := bin? e ``HDiv.hDiv | continue
    let some (a,b) := bin? n ``HMul.hMul | continue
    for (a,b,rule) in [(a,b,``part_le),(b,a,``part_le')] do
      if (lit? a).isSome then continue
      let some h ← proveLe b d | continue
      parts := parts.push (e,mkNatLE e a,mkAppN (mkConst rule) #[a,b,d,h])
      break
  if parts.isEmpty then return some ⟨g,"no part of a number"⟩
  let names ← parts.mapM fun _ => return Expr.fvar (← mkFreshFVarId)
  let put (t : Expr) := t.replace fun x => (parts.findIdx? (·.1 == x)).map (names[·]!)
  let known := parts.map (fun (_,t,h) => (t,h)) ++ facts
  let body := known.foldr (fun (t,_) goal => .forallE `h (put t) goal .default) (put r.expr)
  let type := parts.foldr (fun _ t => .forallE `part Nat.mkType t .default) (body.abstract names)
  let m ← mkFreshExprSyntheticOpaqueMVar type
  g.assign (mkAppN m (parts.map (·.1) ++ known.map (·.2)))
  let old ← (← getLCtx).foldlM (init := #[]) fun out d => do
    return if d.isImplementationDetail || !(← isProp d.type) then out else out.push d.fvarId
  let (_,g) ← (← m.mvarId!.tryClearMany old).intros
  next g

/-- Proves the goal from the local context, or returns what stays open. Unless `again`, it does not ask
what the path could not decide. -/
partial def prove (g : MVarId) (splits : Nat := 3) (again := true) (join := true) : MetaM (Option Open) :=
  withOptions (exponentiation.threshold.set · 4096) do
  let {goals,atoms,..} ← Undecided.known
  let undecided := if again then {} else goals
  if let some r ← Verify.stage "divisionRound" <| divisionRound g (prove · splits again ·) then return r
  if join then
    if let some gs ← upperWord? g then
      for g in gs do
        if let some o ← prove g splits again join then return some o
      return none
  let g ← if join then Verify.stage "joinWords" <| joinWords g else pure g
  g.withContext do
    let mut hyps := #[]
    for d in ← getLCtx do
      unless d.isImplementationDetail do
        if ← isFact d.type then hyps := hyps.push (← instantiateMVars d.type,d.toExpr)
    hyps := Whole.apart hyps
    let names ← Verify.naming
    let shares ← Verify.sharing
    let run (g : MVarId) (hyps : Array (Expr × Expr)) (splits : Nat) : M (Option Open) := g.withContext do
      let p ← Verify.stage "setup" <| Refute.setup (hyps.map (·.1)) (mkConst ``False)
      Verify.stage "models" <| sampled (hyps.map (·.1)) p
      let some g ← Verify.stage "learnAll" <| learnAll g hyps | return none
      let some g' ← Verify.stage "settle" <| settle g | return none
      let some g' ← Verify.stage "powerExits" <| powerExits g' | return none
      let some g' ← Verify.stage "divisionExits" <| divisionExits g' | return none
      if let some r ← Verify.stage "loop" <| loop? g' splits then return r
      Verify.stage "solve" <| solve g' splits
    -- A part of the effort, so that something is left for the whole context.
    let most := (← readThe Core.Context).maxHeartbeats / 1000
    let most := if most = 0 then 1000000 else most
    let part (share : Nat) (k : MetaM (Option Open)) : MetaM Bool := do
      let before ← Meta.saveState
      if let some none ← limited (most/share) k then return true
      before.restore
      return false
    let goal ← instantiateMVars (← g.getType)
    -- The goal may have a name for a choice that is defined by a fact.
    let named := hyps.any fun (p,_) => match eq? p with
      | some (x,t) => x.isFVar && t.isAppOf ``ite && goal.containsFVar x.fvarId!
      | none => false
    -- A search between tested numbers starts in another interval for each outcome of the tests.
    if let some i := goal.find? (·.isAppOfArity ``Halving.Inv 4) then
      if (lit? (i.getArg! 2)).isNone && !hyps.any (·.1.isAppOfArity ``Halving.Inv 4) then
        let tests ← values (hyps.map (·.1)) goal
        if !tests.isEmpty && tests.size ≤ 3 then
          if ← part 2 (valued g hyps tests.toList fun g hyps =>
            (run g hyps splits).run' {undecided,atoms,names,shares}) then return none
    if named || !(factors goal).isEmpty then
      if ← part 2 ((do
        let some g ← learnAll g hyps | return none
        let some g ← settle g | return none
        splitChoices g splits fun g => do
          let some g ← choices g hyps | return some ⟨g,"no choice"⟩
          g.withContext do
            let mut hyps := #[]
            for d in ← getLCtx do
              unless d.isImplementationDetail do
                if ← isFact d.type then hyps := hyps.push (← instantiateMVars d.type,d.toExpr)
            (run g hyps splits).run' {undecided,atoms,names,shares}).run' {undecided,atoms,names,shares}) then return none
    if aboutLoop goal then
      if ← part 2 (do
        let bounds (m : MVarId) (near : Array (Expr × Expr)) := part 8 ((run m near 6).run' {undecided,atoms,names,shares})
        let some (g',own) ← summary g hyps bounds | return some ⟨g,"nothing to leave out"⟩
        (run g' own splits).run' {undecided,atoms,names,shares}) then return none
    if let some own := slice hyps goal then
      if ← part 2 ((run g own splits).run' {undecided,atoms,names,shares}) then return none
    let before ← Meta.saveState
    let some o ← (run g hyps splits).run' {undecided,atoms,names,shares} | return none
    -- Only where all else has failed: more facts make every proof longer.
    unless hasParts (hyps.map (·.1)) do return some o
    let after ← Meta.saveState
    before.restore
    if ← part 2 ((do
      let some g ← learnAll g hyps | return none
      let some g ← settle g | return none
      withParts g (prove · splits again false)).run' {undecided,atoms,names,shares}) then return none
    after.restore
    return some o

end Hence.Core.Tactic
