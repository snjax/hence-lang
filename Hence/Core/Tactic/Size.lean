import Hence.Core.Tactic.Levels

/-! How large an optimum can be.

The code keeps a level or a price in a word, but its property says nothing about words. The limits of the
other numbers in that property do: with balances up to `10^30` a level is not much larger. The parts of the
property without the unknown become numbers with constant limits. A candidate comes from the property at
these limits, and a solver decides whether it holds for all numbers below them. -/
namespace Hence.Core.Tactic.Optima
open Lean Meta

/-- The largest parts of a comparison without `x`. One that contains another is taken apart. -/
private partial def coefficients (x : Expr) (e : Expr) : Option (Array Expr) := do
  let rec sides (e : Expr) : Option (Expr × Expr) :=
    rel? e ``LE.le <|> rel? e ``LT.lt <|> bin? e ``HAdd.hAdd <|> bin? e ``HMul.hMul
  let rec own (e : Expr) (acc : Array Expr) : Option (Array Expr) :=
    if e == x || (lit? e).isSome || acc.contains e then some acc
    else if !e.containsFVar x.fvarId! then some (acc.push e)
    else match sides e with
      | some (a,b) => (own a acc).bind (own b ·)
      | none => match (bin? e ``HPow.hPow).filter fun (_,n) => (lit? n).isSome with
        | some (a,_) => own a acc
        | none => none
  let rec parts (fuel : Nat) (es : Array Expr) : Array Expr := match fuel with
    | 0 => es
    | fuel+1 =>
      match es.findIdx? fun e => es.any fun a => a != e && (e.find? (· == a)).isSome && (sides e).isSome with
      | none => es
      | some i =>
        let (a,b) := (sides es[i]!).get!
        let rest := es.eraseIdx! i
        parts fuel ([a,b].foldl (fun out e => if (lit? e).isSome || out.contains e then out else out.push e) rest)
  return parts 32 (← own e #[])

/-- The value of a polynomial, or whether a comparison holds. -/
private partial def value (known : Array (Expr × Nat)) (e : Expr) : Option Nat := do
  if let some (_,n) := known.find? (·.1 == e) then return n
  if let some n := lit? e then return n
  if let some (a,b) := bin? e ``HAdd.hAdd then return (← value known a) + (← value known b)
  if let some (a,b) := bin? e ``HMul.hMul then return (← value known a) * (← value known b)
  let (a,b) ← bin? e ``HPow.hPow
  return (← value known a) ^ (← (lit? b).filter (· ≤ 8))

private def holds (known : Array (Expr × Nat)) (p : Expr) : Option Bool := do
  if let some (a,b) := rel? p ``LE.le then return (← value known a) ≤ (← value known b)
  let (a,b) ← rel? p ``LT.lt
  return (← value known a) < (← value known b)

/-- An upper bound of a term as a term of the same shape with constants. `limit` gives those of its parts. -/
private partial def above (limit : Expr → MetaM (Option Nat)) (e : Expr) : MetaM (Option Expr) := do
  if (lit? e).isSome then return some e
  for f in [``HAdd.hAdd,``HMul.hMul] do
    if let some (a,b) := bin? e f then
      -- a multiple is one part: the facts limit it as a whole
      if f == ``HMul.hMul && (lit? b).isSome && (bin? a f).isNone then break
      let some a ← above limit a | return none
      let some b ← above limit b | return none
      return some (← mkAppM f #[a,b])
  return (← limit e).map mkNatLit

private def constant (e : Expr) : Option Nat := value #[] e

/-- Constants in the facts that can limit a number. -/
private def constants : MetaM (Array Nat) := do
  let hits ← IO.mkRef (#[] : Array Nat)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    let some (a,b) := rel? t ``LE.le <|> rel? t ``LT.lt | continue
    if a.hasLooseBVars then continue
    if let some n := lit? b then unless (← hits.get).contains n do hits.modify (·.push n)
  return (← hits.get).qsort (· < ·)

/-- An upper bound of the optimum `y` of `P`, with a proof of `y ≤ n`. -/
private def size? (max : Bool) (P y h : Expr) (limit : Expr → MetaM (Option Nat)) (ask : Expr → MetaM (Option Expr)) :
    MetaM (Option (Nat × Expr)) := do
  let some (p,es) ← withLocalDeclD `x (mkConst ``Nat) fun x => do
    let (#[p],others) := parts x (P.beta #[x]) | return none
    -- a smallest number with conditions on others needs these as well
    unless max || others.isEmpty do return none
    let some es := coefficients x p | return none
    return some (← mkLambdaFVars #[x] p,es) | return none
  let mut facts := #[]
  let mut tops : Array (Expr × Option Nat) := #[]
  for e in es do
    let some top ← above limit e | tops := tops.push (e,none); continue
    let some n := constant top | tops := tops.push (e,none); continue
    let some h ← below ask e top | tops := tops.push (e,none); continue
    facts := facts.push (← mkExpectedTypeHint h (mkNatLE e (mkNatLit n)))
    tops := tops.push (e,some n)
  if facts.isEmpty then return none
  -- the property at the limits, where a number without one is small or large
  let mut found := 0
  for free in [0,1,2^64] do
    let known := tops.map fun (e,n) => (e,n.getD free)
    let at_ := fun (n : Nat) => (holds known (p.beta #[mkNatLit n])).getD false
    -- how many bits: the greatest number has the property up to it, the least one from it on
    let bits := (List.range 600).findIdx fun k => at_ (2^k) != max
    if bits < 600 then found := Nat.max found bits
  unless max do
    for bits in [found,found+2,found+16] do
      let n := mkNatLit (2^bits)
      let some e ← anyNumbers facts (p.beta #[n]) es | continue
      return some (2^bits,← mkExpectedTypeHint (mkApp2 (← mkAppM ``And.right #[h]) n e) (mkNatLE y n))
    return none
  let property ← mkExpectedTypeHint (← mkAppM ``And.left #[h]) (P.beta #[y])
  -- the comparison among the conditions of the property
  let rec find (t e : Expr) : Option Expr := match t with
    | .app (.app (.const ``And _) a) b =>
      find a (mkApp3 (mkConst ``And.left) a b e) <|> find b (mkApp3 (mkConst ``And.right) a b e)
    | t => if t == p.beta #[y] then some e else none
  let some own := find (P.beta #[y]) property | return none
  for bits in [found,found+2,found+16] do
    let some e ← anyNumbers (facts.push own) (mkNatLE y (mkNatLit (2^bits))) (es.push y) | continue
    return some (2^bits,e)
  return none

/-- Adds how large the optima are that the goal depends on. `prove` gets linear goals. -/
def sizes (g : MVarId) (prove : MVarId → MetaM Bool) : MetaM (MVarId × Bool) := g.withContext do
  let mut near := (collectFVars {} (← instantiateMVars (← g.getType))).fvarSet
  let mut optima : Array (Bool × Expr × Expr × Expr) := #[]
  let mut behind : Array (FVarId × Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    match ← instantiateMVars d.type with
    | .app (.app (.const ``Math.IsMax _) P) y@(.fvar v) =>
      optima := optima.push (true,P,y,d.toExpr)
      behind := behind.push (v,P)
    | .app (.app (.const ``Math.IsMin _) P) y@(.fvar v) =>
      optima := optima.push (false,P,y,d.toExpr)
      behind := behind.push (v,P)
    | t => if let some (.fvar v,e) := eq? t then behind := behind.push (v,e)
  -- what is computed later stands later
  for (v,e) in behind.reverse do
    if near.contains v then near := (collectFVars {} e).fvarIds.foldl (·.insert ·) near
  let own := optima.filter fun (_,_,y,_) => near.contains y.fvarId!
  let mut g := g
  let mut any_ := false
  for (max,P,y,h) in own do
    let known := g
    let r ← known.withContext do
      let all ← constants
      let ask := fun (p : Expr) => do
        let m ← mkFreshExprSyntheticOpaqueMVar p
        if ← prove m.mvarId! then some <$> instantiateMVars m else pure none
      -- the least constant that limits a part
      let limit := fun (e : Expr) => do
        let mut low := 0
        let mut high := all.size
        while low < high do
          let mid := (low+high)/2
          if (← ask (mkNatLE e (mkNatLit all[mid]!))).isSome then high := mid else low := mid+1
        return all[high]?
      try size? max P y h limit ask catch e => if e.isInterrupt then throw e else pure none
    if let some (n,e) := r then
      any_ := true
      g := (← (← known.withContext <| known.assert `size (mkNatLE y (mkNatLit n)) e).intro1P).2
  return (g,any_)

/-- Whether the goal says that something fits a word or half of one. Then the sizes of the optima matter. -/
def width? (t : Expr) : Bool := (rel? t ``LT.lt).any fun (_,n) => (lit? n).any (2^128 ≤ ·)

/-- A linear solver with all facts about numbers. -/
def plainly (g : MVarId) : MetaM Bool := g.withContext do
  let mut facts := #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← isProp d.type) then facts := facts.push d.toExpr
  let some h ← omega? facts.toList (← instantiateMVars (← g.getType)) | return false
  g.assign h
  return true

end Hence.Core.Tactic.Optima
