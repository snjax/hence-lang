import Hence.Core.Tactic.Refute
import Hence.Core.Tactic.Seal
import Hence.Core.Tactic.Halves
import Hence.Core.Tactic.Whole

/-!
The facts of a path in normal form, once for all of its goals.

A path of the code states each operation. Every goal on that path needs the same consequences: which
operations do not wrap, what two words together are, what a test compares. Here they are derived once
and take the place of the operations in the context.
-/
namespace Hence.Core.Tactic
open Lean Meta

/-- A test that asks only whether numbers are zero. -/
partial def asksForZero (p : Expr) : Bool := match p with
  | .app (.app (.const ``And _) a) b | .app (.app (.const ``Or _) a) b => asksForZero a && asksForZero b
  | .app (.const ``Not _) a => asksForZero a
  | _ => (eq? p).any fun (a,b) => lit? a == some 0 || lit? b == some 0

/-- The variables from which a term subtracts. A subtraction of words is `(a + 2^256 - b) % 2^256`. -/
partial def minuends (e : Expr) (out : VarSet) : VarSet :=
  let out := e.getAppArgs.foldl (fun out a => minuends a out) out
  if !e.isAppOfArity ``HSub.hSub 6 then out else
  let a := e.getArg! 4
  let a := if a.isAppOfArity ``HAdd.hAdd 6 && (lit? (a.getArg! 5)).isSome then a.getArg! 4 else a
  match a with | .fvar v => out.insert v | _ => out

/-- Whether a test compares one of these variables with something. -/
partial def guards (xs : VarSet) (p : Expr) : Bool := match p with
  | .app (.app (.const ``And _) a) b | .app (.app (.const ``Or _) a) b => guards xs a || guards xs b
  | .app (.const ``Not _) a => guards xs a
  | _ => (p.isAppOfArity ``LT.lt 4 || p.isAppOfArity ``LE.le 4) &&
    [p.getArg! 2,p.getArg! 3].any fun x => x.isFVar && xs.contains x.fvarId!

/-- Tests of guesses that were not taken, by their places. Before a solver starts, the code may test a
guess for its result with a long computation. Afterwards that test says nothing new: the result has a
description of its own, which is the invariant of the loop together with the first test behind it.
A test without a product, such as the limit of an amount, bounds the inputs and is never one of them.
Nor is a test for zero: a guess is compared with another number, and with a zero the code leaves a solver out.
Nor is the equation for the two words of a number (`wholes`): it is all that is known about them.
Nor is a comparison with a number from which the rest of the path subtracts. It says that the subtraction does not
wrap, also if the code has computed the other side in another way, such as a fee once in two words for the test and
once in one.
`order` is the order in which the code computes the variables. -/
def rejected (facts : Array Expr) (goal : Expr) (order : FVarId → Nat) : Array Nat := Id.run do
  let variables (e : Expr) := (collectFVars {} e).fvarIds
  let mut defs : VarMap (Array FVarId) := {}
  let mut defines : Array Nat := #[]
  for (v,i) in definitions facts do
    if let some (_,t) := eq? facts[i]! then
      defs := defs.insert v (variables t)
      defines := defines.push i
  for (i,words) in wholes facts do
    if let some (_,t) := eq? facts[i]! then
      for v in words do defs := defs.insert v (variables t)
      defines := defines.push i
  let cone (from_ : Array FVarId) : VarSet := Id.run do
    let mut seen := {}
    let mut todo := from_
    while !todo.isEmpty do
      let v := todo.back!
      todo := todo.pop
      if seen.contains v then continue
      seen := seen.insert v
      todo := todo ++ defs.getD v #[]
    return seen
  let used := cone (variables goal)
  let results := facts.filterMap fun p => if p.isAppOfArity ``Math.Top 2 then
      match p.getArg! 1 with | .fvar v => some (order v) | _ => none
    else none
  let results := results.qsort (· < ·)
  -- long conditions with what only they use, in the order of the code
  let mut long : Array (Nat × Nat × Array FVarId) := #[]
  for h : i in [0:facts.size] do
    if defines.contains i || facts[i].isAppOf ``Math.Top || isLoopLaw facts[i] || asksForZero facts[i] then continue
    let behind := (cone (variables facts[i])).toArray
    let own := behind.filter fun v => defs.contains v && !used.contains v
    let products := product facts[i] || own.any fun v => facts.any fun p =>
      match eq? p with | some (.fvar w,t) => w == v && product t | _ => false
    if own.size > 4 && products then long := long.push (i,behind.foldl (fun m v => max m (order v)) 0,own)
  -- the numbers from which the rest of the path subtracts, with the tests behind the last solver, which always stay
  let candidates := (long.filter fun (_,last,_) => results.any (last < ·)).map (·.1)
  let rest := (Array.range facts.size).filter fun i => !candidates.contains i && !defines.contains i
  let needed := cone (variables goal ++ rest.flatMap fun i => variables facts[i]!)
  let lessened := (rest ++ defines.filter fun i => (eq? facts[i]!).any fun (whole,_) => (variables whole).any needed.contains).foldl
    (fun out i => minuends facts[i]! out) (minuends goal {})
  let inOrder := (long.filter fun (i,_) => !guards lessened facts[i]!).qsort fun a b => a.2.1 < b.2.1
  let mut out := #[]
  let mut exit : Option (Nat × Array FVarId) := none
  for (i,last,own) in inOrder do
    -- the solvers that had ended by then, with the one whose result is the last number of the test
    let ended := (results.filter (· ≤ last)).size
    if ended = results.size then continue
    if ended > 0 then
      if exit.all (·.1 != ended) then exit := some (ended,own); continue
      if exit.any fun (_,first) => own.any first.contains then continue
    out := out.push i
  return out

/-- Puts the normal form of the context in place of the facts for which `skip` is false. A fact with
the name `test` keeps it, and what the context says after the last of them about numbers without a
definition stays behind it. The result is `none` if the facts contradict each other.

The new facts are one theorem about the old ones. Otherwise the proofs of all goals behind them would
lie inside of the steps that led to them. -/
def condense (g : MVarId) (skip : Expr → Bool) : MetaM (Option MVarId) :=
  withOptions (exponentiation.threshold.set · 4096) <| g.withContext do
  let mut all : Array (Expr × Expr × Name) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless ← isFact d.type do continue
    let t ← instantiateMVars d.type
    unless skip t do all := all.push (t,d.toExpr,d.userName.eraseMacroScopes)
  let mut defined : VarSet := {}
  for (p,_) in all do if let some (.fvar v,_) := eq? p then defined := defined.insert v
  let variables (e : Expr) := (collectFVars {} e).fvarIds
  let place := (all.zipIdx.filter fun ((_,_,n),_) => n == `test).back?.elim all.size (·.2)
  let tests := all.filter (·.2.2 == `test)
  let after := (all.extract place all.size).filter fun (p,_,n) => n != `test && !(variables p).any defined.contains
  -- how a search found the start of a solver does not matter once the solver has ended
  let solved := all.filterMap fun (p,_) => if p.isAppOfArity ``Math.Top 2 then some (p.getArg! 0) else none
  let facts := all.filter fun (p,h,n) => n != `test && !after.any (·.2.1 == h) &&
    !(p.isAppOfArity ``Math.Octave.Inv 4 && solved.contains (p.getArg! 0))
  -- nor does the test of a guess that was not taken
  let about := (tests ++ facts.filter fun (p,_) => p.isAppOf ``Math.Top || isLoopLaw p).foldl (fun e (p,_) => mkAnd p e)
    (← instantiateMVars (← g.getType))
  let order := (← getLCtx).foldl (fun (m : VarMap Nat) d => m.insert d.fvarId d.index) {}
  let stale := rejected (facts.map (·.1)) about (order.getD · 0)
  if Verify.hence.core.steps.get (← getOptions) then
    for i in stale do Verify.say m!"  left out, the test of a guess that was not taken: {facts[i]!.1}"
  let facts := (facts.zipIdx.filter fun (_,i) => !stale.contains i).map (·.1)
  -- what the facts say together is known only at the end
  let claim ← mkFreshExprSyntheticOpaqueMVar (mkSort 0)
  let part ← mkFreshExprSyntheticOpaqueMVar claim
  let run : M (Option (Array (Name × Expr))) := do
    let hyps := Whole.apart (Halves.join ((facts ++ after).map fun (p,h,_) => (p,h)))
    let p ← Verify.stage "condense: values" do
      let p ← Refute.setup (hyps.map (·.1)) (mkConst ``False)
      sampled (hyps.map (·.1)) p
      return p
    if (← get).models.isEmpty && !p.loose && Verify.hence.core.steps.get (← getOptions) then
      Verify.say m!"  no sample values: {← p.obstacle}"
    let contradiction : M (Option (Array (Name × Expr))) := do
      claim.mvarId!.assign (mkConst ``False)
      return none
    -- the names for quotients come later, see `learnAll`
    let shares := (← get).shares
    let own := fun (p : Expr) => shares && (eq? p).any fun (v,t) => v.isFVar && isShare t && !(variables t).any defined.contains
    let (names,hyps) := hyps.partition (own ·.1)
    modify ({· with shares := false})
    let some g' ← Verify.stage "condense: learn" <| learnAll part.mvarId! hyps (tests.map (·.1)) names | contradiction
    let some g' ← Verify.stage "condense: settle" <| settle g' | contradiction
    modify ({· with shares})
    g'.withContext do
    let s ← get
    let outer := (← g.getDecl).lctx
    let mut new : Array (Name × Expr × Expr) := #[]
    -- what was learned is in the context, next to the definitions
    let defines : VarSet := s.eqs.foldl (fun m (_,_,h) => match h with | .fvar h => m.insert h | _ => m) {}
    for d in ← getLCtx do
      if d.isImplementationDetail || outer.contains d.fvarId || defines.contains d.fvarId then continue
      -- a fact that has a shorter form by now is still in the context, but not in the state
      if ← isFact d.type then if s.facts.contains d.toExpr then
        new := new.push (`found,← instantiateMVars d.type,d.toExpr)
    let mut ends : Array (Expr × Expr × Expr) := #[]
    for (p,h) in s.raw do
      let r ← Verify.stageOf (return m!"condense: raw {← Verify.brief p}") <| normalize p
      let h ← r.mkCast h
      new := new.push (`found,r.expr,h)
      if r.expr.isAppOfArity ``Math.Top 2 then ends := ends.push (r.expr.getArg! 0,r.expr.getArg! 1,h)
    -- Two solvers with the same condition have found the same number, such as the value of a pool with and without
    -- a fee that is zero. The specification may name either of them.
    for h : i in [0:ends.size] do
      let (P,x,hx) := ends[i]
      let some (_,y,hy) := (ends.extract 0 i).find? fun (Q,y,_) => Q == P && y != x | continue
      let fits (z : Expr) : M (Option Expr) := do
        let q ← mkFreshExprSyntheticOpaqueMVar (P.beta #[z])
        if ← Verify.stage "condense: fits" <| quickly (return (← solve q.mvarId! 0).isNone) then return some (← instantiateMVars q) else return none
      let some p ← fits x | continue
      let some q ← fits y | continue
      new := new.push (`found,mkNatEq x y,← mkAppM ``Math.Top.same #[hx,hy,p,q])
    for (p,h,_) in tests do
      let r ← Verify.stageOf (return m!"condense: test {← Verify.brief p}") <| normalize p
      if r.expr.isConstOf ``False then
        g'.assign (← r.mkCast h)
        return ← contradiction
      new := new.push (`test,r.expr,← r.mkCast h)
    -- a definition is written out everywhere but in the goal
    let mut known : VarMap (Expr × Expr) := {}
    for (p,h,_) in facts do
      if let some (.fvar v,t) := eq? p then
        -- code that compares a word with itself leaves `v = v`, which defines nothing
        unless known.contains v || t.containsFVar v do known := known.insert v (h,t)
    -- A division of two words by one is the division only if its result is a word. The specification may say
    -- so later. The sequence, with everything that it is computed from, then has to be there as the code
    -- states it.
    let mut raw : VarSet := {}
    let mut open_ := s.pending.toArray
    while !open_.isEmpty do
      let v := open_.back!
      open_ := open_.pop
      if raw.contains v then continue
      raw := raw.insert v
      if let some (_,t) := known.get? v then open_ := open_ ++ variables t
    -- A fact may give the value of a variable already, such as the quotient that a sequence computes. The
    -- operations behind it would only come back with all their steps.
    let stated : VarSet := new.foldl (init := {}) fun m (_,p,_) => match eq? p with
      | some (.fvar v,t) => if t.containsFVar v || raw.contains v then m else m.insert v
      | _ => m
    let mut definitions : Array (Name × Expr × Expr) := #[]
    let mut todo := variables (← instantiateMVars (← g.getType))
    for (_,p,_) in new do todo := todo ++ variables p
    for (p,_) in after do todo := todo ++ variables p
    let mut seen : VarSet := {}
    while !todo.isEmpty do
      let v := todo.back!
      todo := todo.pop
      if seen.contains v then continue
      seen := seen.insert v
      if stated.contains v then continue
      let stated? := (known.get? v).map fun (h,t) => (t,h)
      let learned? := (s.eqs.find? (·.1 == .fvar v)).map (·.2)
      -- An input has no operation behind it. What a test says about it, such as `0 = amount`, is all there is,
      -- and the facts have it put in already.
      let some (t,h) := if raw.contains v then stated?.orElse fun _ => learned? else learned?.orElse fun _ => stated? | continue
      definitions := definitions.push (`found,mkNatEq (.fvar v) t,h)
      todo := todo ++ variables t
    new := definitions.reverse ++ new
    if new.isEmpty then return some #[]
    -- a number that a fact introduces exists only here
    let s ← get
    let used (a : Expr) := new.any fun (_,p,_) => (p.find? (· == a)).isSome
    let divisors := if s.pending.isEmpty then #[] else s.divisors.toArray.filter fun d => (variables d).all outer.contains
    let goals := s.failed.filter fun q => (s.asked[q]?.join).isNone
    Undecided.replace {← Undecided.known with goals, divisors, atoms := s.atoms.filter used}
    if new.any fun (_,p,_) => (variables p).any (!outer.contains ·) then throwError "a fact about a new number"
    let (all,proof) := new.pop.foldr (init := (new.back!.2.1,new.back!.2.2)) fun (_,p,h) (q,k) =>
      (mkAnd p q,mkApp4 (mkConst ``And.intro) p q h k)
    g'.assign proof
    claim.mvarId!.assign all
    return some (new.map fun (n,p,_) => (n,p))
  let some new ← run.run' {names := ← Verify.naming, shares := ← Verify.sharing} | do
    let pf ← Verify.stage "condense: contradiction" <| Seal.sealed part (mkConst ``False)
    g.assign (← mkFalseElim (← g.getType) pf)
    return none
  let mut rest ← Verify.stage "condense: seal" <| Seal.sealed part claim
  let mut hyps : Array Hypothesis := #[]
  for h : i in [0:new.size] do
    let (n,p) := new[i]
    if i+1 = new.size then hyps := hyps.push {userName := n, type := p, value := rest}
    else
      hyps := hyps.push {userName := n, type := p, value := ← mkAppM ``And.left #[rest]}
      rest ← mkAppM ``And.right #[rest]
  for (p,h,n) in after do hyps := hyps.push {userName := n, type := p, value := h}
  let (_,g) ← g.assertHypotheses hyps
  return some (← clearAll g (all.map (·.2.1.fvarId!)))

end Hence.Core.Tactic
