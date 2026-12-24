import Hence.Core.Tactic.Loop
import Hence.Core.Tactic.Levels
import Hence.Core.Tactic.Vanish

/-! Whether an optimum exists, asked outside of the context.

The condition of an optimum is a polynomial in a few numbers, such as an amplification or a balance less a
fee. What these numbers are made of does not matter, only which of them are positive. So the question becomes
a statement about any such numbers and is answered without the facts of the method. What it needs is then
proved about each number alone. A number that may be zero gives two cases, and in the case of zero another
number may have to be zero as well: without a balance the level of a pool is zero. -/
namespace Hence.Core.Tactic.Optima
open Lean Meta

/-- The condition of a choice that depends on `x`, without a negation in front. -/
private def choice? (x : FVarId) (e : Expr) : Option Expr := do
  let c ← e.find? fun e => e.isAppOfArity ``ite 5 && e.containsFVar x && !(e.getArg! 1).containsFVar x
  let c := c.getArg! 1
  return c.not?.getD c

/-- The numbers of a polynomial condition other than `x`, or `none` if `x` stands inside of one of them. -/
private partial def numbers (x : Expr) (e : Expr) (acc : Array Expr := #[]) : Option (Array Expr) :=
  if e == x || (lit? e).isSome then some acc
  else match (rel? e ``LE.le <|> rel? e ``LT.lt <|> bin? e ``HAdd.hAdd <|> bin? e ``HMul.hMul) with
    | some (a,b) => (numbers x a acc).bind (numbers x b ·)
    | none =>
      if let .app (.app (.const ``And _) a) b := e then (numbers x a acc).bind (numbers x b ·)
      else if let some (a,_) := (bin? e ``HPow.hPow).filter fun (_,n) => (lit? n).isSome then numbers x a acc
      else if e.containsFVar x.fvarId! then none
      else if acc.contains e then some acc else some (acc.push e)

/-- The number in question, and the statement for `vs` in the place of `as`. -/
private def with_ (t : Expr) (as vs : Array Expr) : Expr :=
  t.replace fun e => (as.findIdx? (· == e)).map (vs[·]!)

/-- Proves `t` for any numbers in the place of `as`, but zero where `zero` says so, if the others are positive.
Returns a proof for any others and those that have to be positive, none of which is `unknown`. -/
private def general? (t : Expr) (as : Array Expr) (zero : Array Bool) (unknown : Array Nat := #[]) : MetaM (Option (Expr × Array Nat)) := do
  let own := (Array.range as.size).filter fun i => !zero[i]!
  let run := withLCtx {} {} <| withLocalDeclsD (own.map fun _ => (`n,fun _ => pure (mkConst ``Nat))) fun vs => do
    let at_ := fun (i : Nat) => match own.findIdx? (· == i) with | some k => vs[k]! | none => mkNatLit 0
    let t := with_ t as ((Array.range as.size).map at_)
    if t.hasFVar && (collectFVars {} t).fvarIds.any fun v => !vs.contains (.fvar v) then return none
    let given := (Array.range own.size).filter fun k => !unknown.contains own[k]!
    withLocalDeclsD (given.map fun k => (`pos,fun _ => pure (mkNatLT (mkNatLit 0) vs[k]!))) fun hs => do
      let m ← mkFreshExprSyntheticOpaqueMVar t
      unless (← prove m.mvarId! 1).isNone do return none
      let proof ← instantiateMVars m
      if proof.hasMVar then return none
      let used := (Array.range hs.size).filter fun k => proof.containsFVar hs[k]!.fvarId!
      return some (← mkLambdaFVars (vs ++ used.map (hs[·]!)) proof,used.map fun k => own[given[k]!]!)
  return (← limited 20000 (try run catch _ => return none)).join

/-- What is known about the numbers: a proof of `0 < a`, or of `a = 0`. -/
private abbrev Signs := Array (Option (Bool × Expr))

private def zeros (s : Signs) : Array Bool := s.map fun x => x.any (!·.1)

/-- Proves the question once it is about numbers alone. `prove` gets the goals about single numbers, `positive`
has tried them before all cases. -/
private partial def signed (g : MVarId) (as : Array Expr) (signs : Signs) (positive : Expr → MetaM (Option Expr))
    (prove : MVarId → MetaM Bool) : MetaM Bool := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let some (start,needed) ← general? t as (zeros signs) | do
    -- another number has to be zero, too
    unless (zeros signs).contains true do return false
    for i in [0:as.size] do
      if let some (true,h) := signs[i]! then
        -- a case that does not occur
        let m ← mkFreshExprSyntheticOpaqueMVar (mkNatEq as[i]! (mkNatLit 0))
        unless h.isAppOf ``Nat.pos_of_ne_zero do continue
        unless ← prove m.mvarId! do continue
        g.assign (← mkFalseElim t (mkApp (← mkAppM ``Nat.ne_of_gt #[h]) (← instantiateMVars m)))
        return true
      if signs[i]!.isSome then continue
      if (← general? t as ((zeros signs).set! i true)).isNone then continue
      let m ← mkFreshExprSyntheticOpaqueMVar (mkNatEq as[i]! (mkNatLit 0))
      if ← prove m.mvarId! then
        return ← signed g as (signs.set! i (some (false,← instantiateMVars m))) positive prove
    return false
  let mut signs := signs
  let mut proof := start
  let mut used := needed
  let mut unknown := #[]
  let mut todo := needed.toList
  while !todo.isEmpty do
    let i := todo.head!
    todo := todo.tail!
    if signs[i]!.isSome then continue
    if let some h ← positive as[i]! then signs := signs.set! i (some (true,h)); continue
    -- the proof may have used more than it needs
    if let some (other,less) ← general? t as (zeros signs) (unknown.push i) then
      unknown := unknown.push i
      proof := other
      used := less
      todo := less.toList
      continue
    let (yes,no) ← g.byCases (mkNatEq as[i]! (mkNatLit 0))
    let more ← no.mvarId.withContext <| mkAppM ``Nat.pos_of_ne_zero #[.fvar no.fvarId]
    unless ← signed yes.mvarId as (signs.set! i (some (false,.fvar yes.fvarId))) positive prove do return false
    return ← signed no.mvarId as (signs.set! i (some (true,more))) positive prove
  let own := (Array.range as.size).filter fun i => !(zeros signs)[i]!
  let mut e := mkAppN proof (own.map (as[·]!) ++ used.map fun i => (signs[i]!.get!).2)
  -- back from zero to the number that is zero
  let mut now := (Array.range as.size).map fun i => if (zeros signs)[i]! then mkNatLit 0 else as[i]!
  for i in [0:as.size] do
    if let some (false,h) := signs[i]! then
      let motive ← withLocalDeclD `n (mkConst ``Nat) fun n => do mkLambdaFVars #[n] (with_ t as (now.set! i n))
      e ← mkEqNDRec motive e (← mkEqSymm h)
      now := now.set! i as[i]!
  g.assign (← mkExpectedTypeHint e t)
  return true

/-- Proves that an optimum exists. `prove` has to restore the state when it fails. -/
partial def outside (g : MVarId) (prove : MVarId → MetaM Bool) : MetaM Bool := do
  let some _ := exists? (← instantiateMVars (← g.getType)) | return false
  let saved ← saveState
  let g ← relations g prove
  g.withContext do
  let known ← IO.mkRef ({} : ExprMap Expr)
  let doubtful ← IO.mkRef ({} : ExprSet)
  let outer ← getLCtx
  -- `failed` is about one case, a proof that does not use its condition is for all of them
  let positive := fun (failed : IO.Ref ExprSet) (a : Expr) => do
    if let some h := (← known.get)[a]? then return some h
    if (← failed.get).contains a then return none
    let m ← mkFreshExprSyntheticOpaqueMVar (mkNatLT (mkNatLit 0) a)
    unless ← prove m.mvarId! do
      failed.modify (·.insert a)
      return none
    let h ← instantiateMVars m
    if (collectFVars {} h).fvarIds.all outer.contains then known.modify (·.insert a h)
    return some h
  let names := #[``ite_true,``ite_false,``not_true_eq_false,``not_false_eq_true]
  let rec cases (g : MVarId) (fuel : Nat) : MetaM Bool := g.withContext do
    let some (_,P) := exists? (← instantiateMVars (← g.getType)) | return false
    let (split,as,given) ← withLocalDeclD `x (mkConst ``Nat) fun x => do
      let p := P.beta #[x]
      if let some c := choice? x.fvarId! p then return (some c,none,#[])
      return (none,numbers x p,(parts x p).2)
    -- what does not depend on the number has to hold
    if split.isNone && !given.isEmpty then
      let mut thms : SimpTheorems := {}
      thms ← thms.addConst ``true_and
      thms ← thms.addConst ``and_true
      let mut out := 0
      for p in given do
        let m ← mkFreshExprSyntheticOpaqueMVar p
        unless ← prove m.mvarId! do return false
        thms ← thms.add (.other (.num `given out)) #[] (← instantiateMVars m)
        out := out + 1
      let ctx ← Simp.mkContext (config := {implicitDefEqProofs := false}) (simpTheorems := #[thms])
        (congrTheorems := ← getSimpCongrTheorems)
      let (some g',_) ← simpTarget g ctx | return true
      if g' == g then return false
      let fuel+1 := fuel | return false
      return ← cases g' fuel
    let some c := split | do
      let some as := as | return false
      -- what may be zero in one case is not tried again in the next one, unless that is not enough
      let before ← saveState
      let failed ← IO.mkRef (← doubtful.get)
      if ← signed g as (as.map fun _ => none) (positive failed) prove then
        doubtful.set (← failed.get)
        return true
      if (← doubtful.get).isEmpty then return false
      before.restore
      return ← signed g as (as.map fun _ => none) (positive (← IO.mkRef {})) prove
    let fuel+1 := fuel | return false
    let (yes,no) ← g.byCases c
    for side in [yes,no] do
      let done ← side.mvarId.withContext do
        -- the cases of one number exclude each other
        if let some h ← omega? (← factsAbout c) (mkConst ``False) then
          side.mvarId.assign (← mkFalseElim (← side.mvarId.getType) h)
          return true
        let mut thms : SimpTheorems := {}
        for n in names do thms ← thms.addConst n
        -- as a rule for the whole condition: `0 = i` must not replace every zero
        let known ← if (← side.fvarId.getType).isAppOf ``Not then mkEqFalse (.fvar side.fvarId) else mkEqTrue (.fvar side.fvarId)
        thms ← thms.add (.fvar side.fvarId) #[] known
        let ctx ← Simp.mkContext (config := {implicitDefEqProofs := false}) (simpTheorems := #[thms])
          (congrTheorems := ← getSimpCongrTheorems)
        let (some g,_) ← simpTarget side.mvarId ctx | return true
        cases g fuel
      unless done do return false
    return true
  let ok ← try cases g 12 catch e => if e.isInterrupt then throw e else pure false
  unless ok do saved.restore
  return ok

/-- The rules about optima that need no search. -/
def direct (g : MVarId) (prove : MVarId → MetaM Bool) : MetaM Bool :=
  outside g prove <||> levels g prove <||> vanish g prove

end Hence.Core.Tactic.Optima
