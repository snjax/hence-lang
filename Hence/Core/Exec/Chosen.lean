import Hence.Core.Tactic.Model
import Hence.Core.Tactic.Arith
import Hence.Core.Math.Cut

/-!
Which unknowns of a long path get a number, and which number answers a choice of the specification.

Code without jumps selects one of a few values by arithmetic, `(if i = 0 then 1 else 0) * (a ^^^ b)`. All that is
computed from such a value has every case in it, and so has the condition of a solver that the specification states
with `if k = i then y else x[k]`. A goal about it takes the cases apart again and again. With a number for `i`
nothing is left to choose, and a pool has only two or three numbers.
-/
namespace Hence.Core.Verify
open Lean Meta Core.Tactic

/-- The number of fields in the value of a word that holds several of them, and 0 for any other term. -/
private partial def shared (e : Expr) : Nat :=
  match bin? e ``HOr.hOr with
  | some (a,b) => let (m,n) := (shared a,shared b); if m = 0 || n = 0 then 0 else m+n
  | none =>
    let e := ((bin? e ``HMod.hMod).map (·.1)).getD e
    let e := ((bin? e ``HShiftLeft.hShiftLeft).map (·.1)).getD e
    if e.isApp && e.getAppFn.isFVar then 1 else 0

/-- The number of words that a path computes or loads. A word with several fields counts for each of them: the path does not
get shorter because its fields share a slot. -/
def operations (facts : Array Expr) : Nat :=
  facts.foldl (init := 0) fun n t => match eq? t with
    | some (a,b) => if a.isFVar && !b.isFVar then n + max 1 (shared b) else n
    | none => n

/-- Whether a path has a solver or many operations. It pays there to bring the facts into a form of their own first. -/
def long? (facts : Array Expr) : Bool := operations facts > 32 || facts.any (·.isAppOf ``Math.Top)

/-- The unknown and the number that a condition compares. -/
private def comparison? (c : Expr) : Option (Expr × Expr) := do
  let (a,b) ← eq? c
  let (x,n) := if a.isFVar then (a,b) else (b,a)
  guard (x.isFVar && (lit? n).isSome)
  return (x,n)

/-- The comparisons of unknowns with numbers in the choices of a term. -/
private partial def choices (e : Expr) (out : Array (Expr × Expr) := #[]) : Array (Expr × Expr) :=
  match e with
  | .app f a =>
    let out := match if e.isAppOfArity ``ite 5 then comparison? (e.getArg! 1) else none with
      | some p => if out.contains p then out else out.push p
      | none => out
    choices a (choices f out)
  | .lam _ t b _ | .forallE _ t b _ => choices b (choices t out)
  | .mdata _ a | .proj _ _ a => choices a out
  | _ => out

/-- Numbers for the unknowns on which at least four facts of a long path depend by a choice, if an unknown is compared
with four of them at most. `computed` tells the words that the path computes: these stay, or their operation is lost. -/
def chosen (facts : Array Expr) (computed : Expr → Bool) : Array (Expr × Expr) := Id.run do
  unless long? facts do return #[]
  let mut found : Array (Expr × Array Expr × Nat) := #[]
  for t in facts do
    let pairs := choices t
    let mut seen : Array Expr := #[]
    for (x,n) in pairs do
      let new := !seen.contains x
      if new then seen := seen.push x
      match found.findIdx? (·.1 == x) with
      | some i => found := found.modify i fun (x,ns,k) =>
        (x,if ns.contains n then ns else ns.push n,if new then k+1 else k)
      | none => found := found.push (x,#[n],1)
  return (found.filter fun (x,ns,k) => k ≥ 4 && ns.size ≤ 4 && !computed x).flatMap fun (x,ns,_) => ns.map (x,·)

/-- The numbers of which the facts state the condition `P`, or that it fails for the next one. A loop without a solver
says so in its invariant: `lo * lo ≤ y` and `y < (hi+1) * (hi+1)`. Of several conditions one is enough. -/
def fulfilling (P : Expr) (greatest : Bool) : MetaM (Array Expr) := do
  let .lam _ _ body _ := P | return #[]
  let rec parts (e : Expr) : Array Expr := match e with
    | .app (.app (.const ``And _) a) b => parts a ++ parts b
    | e => if e.hasLooseBVars then #[e] else #[]
  let fails (e : Expr) : Expr := match e with
    | .app (.const ``Not _) e => e
    | e => match rel? e ``LE.le, rel? e ``LT.lt with
      | some (a,b), _ => mkNatLT b a
      | _, some (a,b) => mkNatLE b a
      | _, _ => mkNot e
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    unless ← isProp t do continue
    for p in parts body do
      for next in [false,true] do
        let x? ← withNewMCtxDepth do
          let x ← mkFreshExprMVar (mkConst ``Nat)
          let other := if greatest then mkNatAdd x (mkNatLit 1) else mkNatSub x (mkNatLit 1)
          let goal := if next then fails (p.instantiate1 other) else p.instantiate1 x
          unless ← withReducibleAndInstances <| isDefEqGuarded goal t do return none
          let x ← instantiateMVars x
          return if x.hasMVar then none else some x
        if let some x := x? then unless out.contains x || (lit? x).isSome do out := out.push x
  return out

/-- The words in what the path has to show, such as the data that it returns and what it has stored, as they are written
there. The number of a choice mostly ends up there. The rest of the specification is the last part of the goal. Its words are
no guess, and a path that fails shows nothing. -/
def shown (g : MVarId) (P : Expr) : MetaM (Array Expr) := do
  let own := (collectFVars {} P).fvarSet
  let .app shows _ ← instantiateMVars (← g.getType) | return #[]
  let goal := shows.replace fun e => if e == P then some (mkNatLit 0) else none
  let out ← IO.mkRef (#[] : Array Expr)
  goal.forEach' fun e => do
    if e.hasLooseBVars || !(e.isApp || e.isFVar) || !e.hasFVar then return true
    unless (← inferType e).isConstOf ``Nat do return true
    if e.isFVar && own.contains e.fvarId! then return false
    unless (← out.get).contains e do out.modify (·.push e)
    return false
  let out ← out.get
  -- many words of a long path are no guess any more
  return if out.size ≤ 8 then out else #[]

/-- The numbers `x - (n/x < x)` for the comparisons `n/x < x` in a term. Code that finds a root without a loop ends like
this. The comparison is the mark, because a sum that takes the root at once has one remainder for both operations. It is
only a guess here: the proof looks at all operations, see `Math.Babylon.code`. -/
private def corrected (values : VarMap Expr) (e : Expr) (out : Array Expr) : Array Expr := Id.run do
  let divides (u x : Expr) : Bool :=
    let u := match u with | .fvar v => (values.get? v).getD u | _ => u
    (bin? u ``HDiv.hDiv).any (·.2 == x)
  let root? (f : Expr) : Option Expr := do
    guard (f.isAppOfArity ``ite 5 && lit? (f.getArg! 3) == some 1 && lit? (f.getArg! 4) == some 0)
    let (u,x) ← rel? (f.getArg! 1) ``LT.lt
    guard (divides u x)
    let size := mkNatLit EVM.modulus
    return mkNatMod (mkNatSub (mkNatAdd x size) f) size
  let mut out := out
  let mut todo := [e]
  let mut seen : Tactic.ExprSet := {}
  while !todo.isEmpty do
    let e :: rest := todo | break
    todo := rest
    if seen.contains e then continue
    seen := seen.insert e
    if let some x := root? e then if !x.hasLooseBVars && !out.contains x then out := out.push x
    match e with
    | .app f a => todo := f :: a :: todo
    -- the state after the method is a function of the key, and a root may only stand there
    | .lam _ t b _ | .forallE _ t b _ => todo := t :: b :: todo
    | .mdata _ a => todo := a :: todo
    | _ => pure ()
  return out

/-- The quotients of a sum or a difference with one of these roots: an equation of degree two ends like this. -/
private def quotients (values : VarMap Expr) (roots : Array Expr) (e : Expr) (out : Array Expr) : Array Expr := Id.run do
  if roots.isEmpty then return out
  let rec summand (fuel : Nat) (e : Expr) : Bool :=
    if roots.contains e then true else match fuel with
    | 0 => false
    | fuel+1 => match e, bin? e ``HMod.hMod with
      | .fvar v, _ => (values.get? v).any (summand fuel)
      | _, some (a,_) => summand fuel a
      | _, none => (bin? e ``HAdd.hAdd <|> bin? e ``HSub.hSub).any fun (a,b) => summand fuel a || summand fuel b
  let mut out := out
  let mut todo := [e]
  let mut seen : Tactic.ExprSet := {}
  while !todo.isEmpty do
    let e :: rest := todo | break
    todo := rest
    if seen.contains e then continue
    seen := seen.insert e
    if !e.hasLooseBVars then
      if let some (a,_) := bin? e ``HDiv.hDiv <|> bin? e ``HShiftRight.hShiftRight then
        if summand 8 a && !out.contains e then out := out.push e
    match e with
    | .app f a => todo := f :: a :: todo
    | .lam _ t b _ | .forallE _ t b _ => todo := t :: b :: todo
    | .mdata _ a => todo := a :: todo
    | _ => pure ()
  return out

/-- The numbers that the loops of a path have found, in the order in which the code computes them. The second part
are those that hardly answer this choice: the numbers that have answered another one, because the second of two
equations of the same form would be tried with the root of the first, and then what the condition `P` itself is
computed from. One of them fits only where two conditions say the same, and that has a short proof. -/
def solutions (g : MVarId) (P : Expr) (greatest : Bool) (picked : Array Expr := #[]) :
    MetaM (Array Expr × Array Expr) := g.withContext do
  let mut out := #[]
  let mut values : VarMap Expr := {}
  let mut terms := #[]
  let mut tops : Array (Expr × Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some (_,.fvar v,t) := (← instantiateMVars d.type).eq? then values := values.insertIfNew v t
    match (← instantiateMVars d.type).getAppFnArgs with
    | (``Math.Top,#[Q,x]) =>
      out := out.push (if greatest then x else mkNatAdd x (mkNatLit 1))
      tops := tops.push (Q,x)
    | (``Math.Halving.Inv,#[_,_,lo,hi]) => out := out.push (if greatest then lo else hi)
    | _ => terms := terms.push (← instantiateMVars d.type)
  let roots := (terms.push (← instantiateMVars (← g.getType))).foldl (fun out t => corrected values t out) #[]
  let square (e : Expr) := (bin? e ``HMul.hMul).any fun (a,b) => a.isBVar && a == b
  let squares := (tops.filter fun (Q,_) => (Q.find? square).isSome).map (·.2)
  let halves := (terms.push (← instantiateMVars (← g.getType))).foldl (fun out t => quotients values (squares ++ roots) t out) #[]
  out := out ++ (roots ++ halves).map fun x => if greatest then x else mkNatAdd x (mkNatLit 1)
  if out.isEmpty then
    out ← fulfilling P greatest
    for x in ← shown g P do unless out.contains x do out := out.push x
  let variables (e : Expr) := (collectFVars {} e).fvarIds
  let mut behind : VarSet := {}
  -- what comes after the choice may mention every number of the path
  let mut todo := variables P
  while !todo.isEmpty do
    let v := todo.back!
    todo := todo.pop
    if behind.contains v then continue
    behind := behind.insert v
    if let some t := values.get? v then todo := todo ++ variables t
  let (old,new) := out.partition fun x => (variables x).any behind.contains
  let (used,free) := new.partition picked.contains
  return (free,used ++ old)

end Hence.Core.Verify
