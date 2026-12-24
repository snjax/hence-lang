import Hence.Core.Tactic.Arith

/-! The order of two optima of one polynomial in other numbers.

A pool with less in it has a lower level. The levels solve the same equation, in which some numbers of one
are at most those of the other. What stands in these places is compared part by part and becomes a number.
A solver can decide what is left about a handful of numbers. -/
namespace Hence.Core.Tactic.Optima
open Lean Meta

/-- The comparisons in `p` that mention `x`, and its other parts. -/
partial def parts (x : Expr) (p : Expr) : Array Expr × Array Expr :=
  match p with
  | .app (.app (.const ``And _) a) b =>
    let (own,other) := parts x a
    let (own',other') := parts x b
    (own ++ own',other ++ other')
  | _ => if p.containsFVar x.fvarId! then (#[p],#[]) else (#[],#[p])

/-- Two terms of one shape as places where they differ. The flag says that they share nothing but numbers,
so that they are one place. -/
private partial def places (x a b : Expr) : Option (Bool × Array (Expr × Expr)) :=
  if a == b then some ((lit? a).isSome,#[])
  else
    let node (a a' b b' : Expr) : Option (Bool × Array (Expr × Expr)) := do
      let (l,ps) ← places x a b
      let (r,qs) ← places x a' b'
      return (l && r,qs.foldl (fun ps q => if ps.contains q then ps else ps.push q) ps)
    let same := [``HAdd.hAdd,``HMul.hMul].findSome? fun f => match bin? a f,bin? b f with
      | some (a,a'),some (b,b') => some (a,a',b,b')
      | _,_ => none
    let deeper := same.bind fun (a,a',b,b') => node a a' b b'
    match deeper with
    | some (true,_) => some (true,#[(a,b)])
    | some r => some r
    | none => if a.containsFVar x.fvarId! || b.containsFVar x.fvarId! then none else some (true,#[(a,b)])

/-- The facts whose variables all occur in `p`. -/
def factsAbout (p : Expr) : MetaM (List Expr) := do
  let about := (collectFVars {} p).fvarIds
  let mut facts := #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← isProp d.type) then
      let t ← instantiateMVars d.type
      if numeric t && (collectFVars {} t).fvarIds.all about.contains then facts := facts.push d.toExpr
  return facts.toList

/-- `a ≤ b` part by part. -/
partial def below (prove : Expr → MetaM (Option Expr)) (a b : Expr) : MetaM (Option Expr) := do
  if a == b then return some (← mkAppM ``Nat.le_refl #[a])
  for (f,rule) in [(``HAdd.hAdd,``Nat.add_le_add),(``HMul.hMul,``Nat.mul_le_mul)] do
    if let some (a,a') := bin? a f then
      if let some (b,b') := bin? b f then
        if let some h ← below prove a b then
          if let some h' ← below prove a' b' then return some (← mkAppM rule #[h,h'])
  prove (mkNatLE a b)

/-- The largest parts of a polynomial statement that are neither sums nor products. -/
private partial def atoms (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  if (lit? e).isSome then acc
  else match rel? e ``LE.le <|> rel? e ``LT.lt <|> bin? e ``HAdd.hAdd <|> bin? e ``HMul.hMul with
    | some (a,b) => atoms b (atoms a acc)
    | none => match (bin? e ``HPow.hPow).filter fun (_,n) => (lit? n).isSome with
      | some (a,_) => atoms a acc
      | none => if acc.contains e then acc else acc.push e

/-- Proves `goal` from `facts` as a statement about any numbers in the place of the given terms. -/
private def anyNumbers (facts : Array Expr) (goal : Expr) (places : Array Expr) : MetaM (Option Expr) := do
  let types ← facts.mapM fun f => do instantiateMVars (← inferType f)
  let all := types.foldr (fun p t => .forallE `h p t .default) goal
  -- the larger terms first, so that no smaller one is taken out of them
  let mut terms := places
  let mut names ← places.mapM fun _ => return mkFVar (← mkFreshFVarId)
  let place := fun (terms names : Array Expr) (e : Expr) =>
    e.replace fun e => (terms.findIdx? (· == e)).map (names[·]!)
  let mut rest := place terms names goal
  for t in types do rest := mkAnd rest (place terms names t)
  let mut left := #[]
  for p in [goal] ++ types.toList do left := atoms (place terms names p) left
  for a in left do
    if names.contains a then continue
    if a.hasLooseBVars then return none
    terms := terms.push a
    names := names.push (mkFVar (← mkFreshFVarId))
  let body := (place terms names all).abstract names
  let statement := terms.foldr (fun _ t => .forallE `v (mkConst ``Nat) t .default) body
  let (.proved,some p) ← Solver.decide statement true | return none
  return some (mkAppN p (terms ++ facts))

/-- Proves `a ≤ b` for optima `a` and `b` of the same polynomial in other numbers. `prove` has to restore the
state when it fails. -/
def levels (g : MVarId) (prove : MVarId → MetaM Bool) : MetaM Bool := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let some (a,b) := rel? t ``LE.le | return false
  unless a.isFVar && b.isFVar do return false
  let known (y : Expr) : MetaM (Option (Bool × Expr × Expr)) := do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      match (← instantiateMVars d.type) with
      | .app (.app (.const ``Math.IsMax _) P) z => if z == y then return some (true,P,d.toExpr)
      | .app (.app (.const ``Math.IsMin _) P) z => if z == y then return some (false,P,d.toExpr)
      | _ => pure ()
    return none
  let some (maxA,P,ha) ← known a | return false
  let some (maxB,Q,hb) ← known b | return false
  let saved ← saveState
  let seen ← IO.mkRef ({} : ExprMap (Option Expr))
  let ask := fun (p : Expr) => do
    if let some r := (← seen.get)[p]? then return r
    let m ← mkFreshExprSyntheticOpaqueMVar p
    let r ← if ← prove m.mvarId! then some <$> instantiateMVars m else pure none
    seen.modify (·.insert p r)
    return r
  let run : MetaM Bool := do
    -- the places where the two polynomials differ
    let differ ← withLocalDeclD `x (mkConst ``Nat) fun x => do
      let (#[p],_) := parts x (P.beta #[x]) | return none
      let (#[q],_) := parts x (Q.beta #[x]) | return none
      let some (l,r) := rel? p ``LE.le | return none
      let some (l',r') := rel? q ``LE.le | return none
      let pair (l' r' : Expr) := do
        let (_,ps) ← places x l l'
        let (_,qs) ← places x r r'
        return qs.foldl (fun ps q => if ps.contains q then ps else ps.push q) ps
      let direct := pair l' r'
      let crossed := pair r' l'
      return if maxA == maxB then direct else crossed
    let some differ := differ | return false
    if differ.isEmpty || 6 < differ.size then return false
    let mut order := #[]
    for (u,v) in differ do
      if let some h ← below ask u v then order := order.push h
      else if let some h ← below ask v u then order := order.push h
    if order.size < differ.size then return false
    let places := differ.flatMap fun (u,v) => #[u,v]
    -- the smallest is at most any other number with its property, the greatest at least
    let holdsA := (← mkAppM ``And.left #[ha],P,a)
    let holdsB := (← mkAppM ``And.left #[hb],Q,b)
    let (known,goal,finish) ←
      if !maxA then pure ([holdsB],P.beta #[b],fun p => mkAppM ``And.right #[ha] >>= fun h => return mkApp2 h b p)
      else if maxB then pure ([holdsA],Q.beta #[a],fun p => mkAppM ``And.right #[hb] >>= fun h => return mkApp2 h a p)
      else pure ([holdsA,holdsB],t,pure)
    let mut facts := order
    for (h,R,y) in known do facts := facts.push (← mkExpectedTypeHint h (R.beta #[y]))
    let mut split := #[]
    for f in facts do
      let mut todo := [f]
      while !todo.isEmpty do
        let f := todo.head!
        todo := todo.tail!
        match ← instantiateMVars (← inferType f) with
        | .app (.app (.const ``And _) p) q =>
          todo := mkApp3 (mkConst ``And.left) p q f :: mkApp3 (mkConst ``And.right) p q f :: todo
        | p => if (rel? p ``LE.le).isSome then split := split.push f
    -- parts of the property that the other number does not appear in
    let rec whole (goal : Expr) : MetaM (Option Expr) := do
      if let .app (.app (.const ``And _) p) q := goal then
        let some h ← whole p | return none
        let some h' ← whole q | return none
        return some (mkApp4 (mkConst ``And.intro) p q h h')
      if let some h ← anyNumbers split goal places then return some h
      let mut more := split
      for f in split.filter (!order.contains ·) do
        let shared := (atoms (← instantiateMVars (← inferType f))).filter fun e =>
          !(places.any fun p => (p.find? (· == e)).isSome) && e != a && e != b && !e.hasLooseBVars
        for e in shared do
          if let some h ← ask (mkNatLT (mkNatLit 0) e) then more := more.push h
      if more.size > split.size then if let some h ← anyNumbers more goal places then return some h
      if goal == t || goal.containsFVar b.fvarId! || goal.containsFVar a.fvarId! then return none
      ask goal
    let some p ← whole goal | return false
    g.assign (← mkExpectedTypeHint (← finish p) t)
    return true
  let ok ← try run catch e => if e.isInterrupt then throw e else pure false
  unless ok do saved.restore
  return ok

end Hence.Core.Tactic.Optima
