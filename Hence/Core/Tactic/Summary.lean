import Hence.Core.Tactic.Arith
import Hence.Core.Tactic.Report
import Hence.Core.Tactic.Samples

/-! What a solver's condition is about. A path computes many words before it reaches a loop, and most
of them say nothing about it. Two kinds of values matter only through their bounds: those that the
code chose by an input without a jump, and those that an earlier solver has found. -/
namespace Hence.Core.Tactic
open Lean Meta

namespace Summary

/-- The numbers and the entries of tables in a term. -/
partial def unknowns (e : Expr) (acc : ExprSet := {}) : ExprSet := Id.run do
  match e with
  | .fvar _ => return acc.insert e
  | .app .. =>
    if e.getAppFn.isFVar then return if e.hasLooseBVars then acc else acc.insert e
    return e.getAppArgs.foldl (fun acc a => unknowns a acc) acc
  | .lam _ t b _ | .forallE _ t b _ => return unknowns b (unknowns t acc)
  | .letE _ _ v b _ => return unknowns b (unknowns v acc)
  | .mdata _ b | .proj _ _ b => return unknowns b acc
  | _ => return acc

/-- What the code computes: a variable and its term. -/
abbrev Defs := VarMap Expr

def defsOf (hyps : Array (Expr × Expr)) : Defs := Id.run do
  let mut defs : Defs := {}
  for (v,i) in definitions (hyps.map (·.1)) do
    if let some (_,t) := eq? hyps[i]!.1 then defs := defs.insert v t
  return defs

/-- The words behind a term, and the unknowns that they are computed from. -/
partial def behind (defs : Defs) (e : Expr) (acc : VarSet × ExprSet := ({},{})) : VarSet × ExprSet := Id.run do
  let mut acc := acc
  for x in unknowns e do
    match x with
    | .fvar v => match defs[v]? with
      | some t => unless acc.1.contains v do acc := behind defs t (acc.1.insert v,acc.2)
      | none => acc := (acc.1,acc.2.insert x)
    | _ => acc := (acc.1,acc.2.insert x)
  return acc

/-- `1` or `0`, depending on whether an input has a certain value. Equations can lead back to a variable in `seen`. -/
partial def isFlag (defs : Defs) (e : Expr) (seen : VarSet := {}) : Bool := Id.run do
  if let .fvar v := e then return !seen.contains v && (defs[v]?).any (isFlag defs · (seen.insert v))
  let input (c : Expr) : Bool := (eq? c).any fun (a,b) =>
    let free (x : Expr) := x.isFVar && !defs.contains x.fvarId!
    free a && (lit? b).isSome || free b && (lit? a).isSome
  if e.isAppOfArity ``EVM.flag 2 then return input (e.getArg! 0)
  return e.isAppOfArity ``ite 5 && input (e.getArg! 1) && (lit? (e.getArg! 3)).isSome && (lit? (e.getArg! 4)).isSome

/-- Whether a term only chooses between values: with XOR or OR and with products by a flag, or as the
law of a place where paths meet. A choice that depends on `state`, the variables of the loops, is a step
of a loop: there the condition says what the value is. -/
partial def chosen (defs : Defs) (state : ExprSet) (e : Expr) : StateM (VarMap Bool) Bool := do
  if let .fvar v := e then
    if let some b := (← get)[v]? then return b
    -- Two conditions can define two numbers by each other. The way back to `v` says nothing about it.
    modify (·.insert v false)
    let b ← match defs[v]? with
      | some t => chosen defs state t
      | none => pure false
    modify (·.insert v b)
    return b
  if isFlag defs e then return true
  if e.isAppOfArity ``ite 5 && (e.getArg! 0).isConstOf ``Nat then
    if (lit? (e.getArg! 3)).isSome && (lit? (e.getArg! 4)).isSome then return false
    return !(behind defs (e.getArg! 1)).2.any state.contains
  if let some (a,_) := bin? e ``HMod.hMod then return ← chosen defs state a
  for op in [``HXor.hXor,``HOr.hOr] do
    if let some (a,b) := bin? e op then return (← chosen defs state a) || (← chosen defs state b)
  if let some (a,b) := bin? e ``HMul.hMul then return isFlag defs a || isFlag defs b
  return false

/-- Whether a term is a quotient, or a word that the code computes as one. -/
def isQuotient (defs : Defs) (e : Expr) : Bool := Id.run do
  let mut e := match e with | .fvar v => defs.getD v e | _ => e
  if let some (a,n) := bin? e ``HMod.hMod then if (lit? n).isSome then e := a
  return (bin? e ``HDiv.hDiv).isSome

/-- The chosen values that a term reads, also through the words it uses. With `quotients` these count as well. -/
partial def choices (defs : Defs) (state : ExprSet) (e : Expr) (quotients := false) :
    StateM (VarMap Bool × VarSet × Array Expr) Unit := do
  let (seen,_,_) ← get
  let (b,seen) := (chosen defs state e).run seen
  modify fun (_,s) => (seen,s)
  if (b || quotients && isQuotient defs e) && !e.hasLooseBVars then
    unless isFlag defs e do modify fun (m,s,out) => (m,s,if out.contains e then out else out.push e)
    return
  match e with
  | .fvar v =>
    let (_,done,_) ← get
    unless done.contains v do
      modify fun (m,s,out) => (m,s.insert v,out)
      if let some t := defs[v]? then choices defs state t quotients
  | .app .. => for a in e.getAppArgs do choices defs state a quotients
  | .lam _ _ b _ | .forallE _ _ b _ | .mdata _ b => choices defs state b quotients
  | _ => return

/-- `v = t` or `v < 2^256` for a computed word: it matters where the word is used. A second equation
is a test of the word, and matters for all that the word is computed from. -/
def ofWord? (defs : Defs) (p : Expr) : Option FVarId := do
  if let some (.fvar v,t) := eq? p then
    guard (defs[v]? == some t)
    return v
  let (.fvar v,n) ← rel? p ``LT.lt | none
  guard (defs.contains v && (lit? n).any (EVM.modulus ≤ ·))
  return v

/-- The variables of the loops that a proposition speaks about. -/
partial def loops (p : Expr) : Array Expr := Id.run do
  if p.isAppOfArity ``And 2 then return loops (p.getArg! 0) ++ loops (p.getArg! 1)
  if p.isAppOfArity ``Math.Top 2 then return #[p.getArg! 1]
  if isLoopLaw p then return p.getAppArgs.extract 2 p.getAppNumArgs
  return #[]

/-- The hypotheses about the same quantities as the goal. One that is computed with at most `size`
words may bring in `more` others, such as the second part of a bounded sum. -/
def about (defs : Defs) (hyps : Array (Expr × Expr)) (goal : Expr) (more size : Nat) : Array (Expr × Expr) := Id.run do
  let mut (words,own) := behind defs goal
  -- The two ends of a search belong together.
  for (p,_) in hyps do
    let state := loops p
    if state.any fun x => (unknowns x).any own.contains then
      for x in state do own := (behind defs x (words,own)).2
  let mut kept : Array Bool := Array.replicate hyps.size false
  for ((p,_),i) in hyps.zipIdx do
    if (ofWord? defs p).isSome then continue
    let (ws,us) := behind defs p
    let far := us.fold (fun n x => if own.contains x then n else n+1) 0
    if us.isEmpty then continue
    if far = 0 || far < us.size && far ≤ more && ws.size ≤ size && (loops p).isEmpty then
      kept := kept.set! i true
      for w in ws do words := words.insert w
  return hyps.zipIdx.filterMap fun ((p,h),i) =>
    let keep := match ofWord? defs p with
      | some v => words.contains v
      | none => kept[i]!
    if keep then some (p,h) else none

/-- The least and the greatest value of a term among values that satisfy the hypotheses. Those that the path knows
come first: they satisfy more than these hypotheses, and a search by chance can miss a choice with several tests.
Without values the result says how to find out why. -/
def range (hyps : Array (Expr × Expr)) (e : Expr) : MetaM (Except (MetaM MessageData) (Nat × Nat)) := do
  let p ← Refute.setup (hyps.map (·.1)) (mkConst ``False)
  if p.loose then return .error p.obstacle
  let (c,s) ← (Refute.term e [] 60).run {atoms := p.atoms}
  if s.atoms.size > p.atoms.size then return .error (pure "the term has other unknowns")
  let known := p.recall (← (← Undecided.store).get).samples
  let values := (p.raised (if known.isEmpty then p.models 6 200 else known)).map c.run
  let some v := values[0]? | return .error p.obstacle
  return .ok (values.foldl min v,values.foldl max v)

/-- Upper bounds to try, from the values that occur upwards: the numbers that the hypotheses mention, and
twice these numbers, for a sum with something that they bound, such as `d+1`. -/
def limits (hyps : Array (Expr × Expr)) (top : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  for (p,_) in hyps do
    for n in Refute.literals p do
      for n in [n,2*n] do
        if top ≤ n && n < EVM.modulus-1 && !out.contains n then out := out.push n
  return (out.qsort (· < ·)).extract 0 3

end Summary

/-- The goal with a number in place of every chosen value, and the hypotheses that are left for it.
`prove` establishes the bounds of these values from the given hypotheses. -/
def summary (g : MVarId) (hyps : Array (Expr × Expr)) (prove : MVarId → Array (Expr × Expr) → MetaM Bool) :
    MetaM (Option (MVarId × Array (Expr × Expr))) := g.withContext do
  let goal ← instantiateMVars (← g.getType)
  let defs := Summary.defsOf hyps
  let state := hyps.foldl (fun acc (p,_) => (Summary.loops p).foldl (fun acc x => Summary.unknowns x acc) acc) {}
  let state := (Summary.loops goal).foldl (fun acc x => Summary.unknowns x acc) state
  -- The condition of a search reads its values through sums, differences and products. How a quotient or a choice among them
  -- was computed says nothing about its solution, only the bounds do.
  let search := [``Math.Halving.Inv,``Math.Octave.Inv].any (goal.isAppOfArity · 4)
  let read := if search then ((Summary.choices defs state (goal.getArg! 0) true).run ({},{},#[])).2.2.2 else #[]
  let free := read.foldl (fun defs t => match t with | .fvar v => defs.erase v | _ => defs) defs
  let ts := ((Summary.choices free state goal).run ({},{},read)).2.2.2
  let report (line : MetaM MessageData) : MetaM Unit := do
    if Hence.Core.Verify.hence.core.steps.get (← getOptions) then Hence.Core.Verify.say m!"    {← line}"
  -- the bound of a number that an earlier search has found
  let hyps := hyps ++ hyps.filterMap fun (p,h) => if p.isAppOfArity ``Math.Halving.Inv 4 && (lit? (p.getArg! 1)).isSome then
      some (mkNatLE (p.getArg! 3) (p.getArg! 1),mkAppN (mkConst ``Math.Halving.Inv.within) #[p.getArg! 0,p.getArg! 2,p.getArg! 3,p.getArg! 1,h]) else none
  let mut kept := #[]
  let mut bounds : Array (Expr × Expr) := #[]
  let mut limits : Array (Nat × Nat) := #[]
  for t in ts do
    let near := Summary.about defs hyps t 2 12
    let (least,top) ← match ← Summary.range near t with
      | .ok r => pure r
      | .error why => report (return m!"no values for {t}: {← why}"); continue
    let mut found := none
    for n in Summary.limits near top do
      -- That a value is positive can follow from a later test, such as one of a product with it.
      for low in if 0 < least then [1,0] else [0] do
        if found.isNone then
          let m ← mkFreshExprSyntheticOpaqueMVar (mkAnd (mkNatLE (mkNatLit low) t) (mkNatLE t (mkNatLit n)))
          if ← prove m.mvarId! near then found := some (low,n,← instantiateMVars m)
    -- A value without a bound stays as it is.
    let some (low,n,h) := found | report (pure m!"no bound for {t}, seen from {least} to {top}"); continue
    report (pure m!"a number from {low} to {n} for {t}")
    kept := kept.push t
    limits := limits.push (low,n)
    bounds := bounds.push (t,h)
  let ts := kept
  let decls := ts.mapIdx fun i _ => ((`chosen).appendIndexAfter (i+1),fun _ => pure (mkConst ``Nat))
  let (type,same,proofs) ← withLocalDeclsD decls fun xs => do
    let swap (e : Expr) := e.replace fun e => (ts.findIdx? (· == e)).map (xs[·]!)
    let sizes := xs.zipIdx.map fun (x,i) =>
      let (low,top) := limits[i]!
      (mkAnd (mkNatLE (mkNatLit low) x) (mkNatLE x (mkNatLit top)),bounds[i]!.2)
    -- a word that got a number is not computed any more
    let hyps := hyps.filter fun (p,_) => !(eq? p).any fun (x,t) => x.isFVar && ts.contains x && defs[x.fvarId!]? == some t
    let hyps := hyps.map fun (p,h) => (swap p,h)
    let goal := swap goal
    let own := Summary.about (Summary.defsOf hyps) hyps goal 1 0
    let (new,same) := own.partition fun (p,_) => p.hasAnyFVar fun v => xs.contains (.fvar v)
    let new := sizes ++ new
    let type := new.foldr (fun (p,_) b => .forallE `h p b .default) goal
    return (← mkForallFVars xs type,same,new.map (·.2))
  if ts.isEmpty && same.size + 8 > hyps.size then return none
  let m ← mkFreshExprSyntheticOpaqueMVar type
  g.assign (mkAppN m (ts ++ proofs))
  let (fs,g) ← m.mvarId!.introNP (ts.size+proofs.size)
  g.withContext do
    let new ← (fs.extract ts.size fs.size).mapM fun f => do return (← instantiateMVars (← f.getType),mkFVar f)
    return some (g,same ++ new)

end Hence.Core.Tactic
