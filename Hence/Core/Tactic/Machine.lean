import Hence.Core.Math.Exact
import Hence.Core.Math.Root
import Hence.Core.Tactic.Close

/-!
Sequences of machine operations with one known result, such as the division of a double word.

A sequence is a theorem. Its equations `x = operation` list the code, one per operation; other
premises are conditions on the inputs. Matching runs from the result back to the inputs, through
equations for variables in the context or through nested terms. The operations of a match are not
normalized one by one.
-/
namespace Hence.Core.Tactic
open Lean Meta

/-- The known sequences. -/
def sequences : List Name := [``Math.Exact.high,``Math.Exact.high',``Math.Exact.quotient,``Math.Exact.remainder,``Math.Exact.remainder',
  ``Math.Exact.left,``Math.Exact.left_word,``Math.Babylon.code]

theorem swap_add {x a b m : Nat} (h : x = (a+b)%m) : x = (b+a)%m := by rw [Nat.add_comm]; exact h
theorem times_one {v x m : Nat} (h : v = x % m) : v = x*1 % m := by rw [Nat.mul_one]; exact h
theorem swap_mul {x a b m : Nat} (h : x = a*b%m) : x = b*a%m := by rw [Nat.mul_comm]; exact h
/-- MULMOD, whose value for the modulus zero is zero. -/
theorem swap_mulmod {x a b d : Nat} {i : Decidable (d = 0)} (h : x = if d = 0 then 0 else a*b%d) :
    x = if d = 0 then 0 else b*a%d := by rw [Nat.mul_comm b]; exact h
theorem swap_and {x a b : Nat} (h : x = a &&& b) : x = b &&& a := by rw [Nat.and_comm]; exact h
theorem swap_or {x a b : Nat} (h : x = a ||| b) : x = b ||| a := by rw [Nat.or_comm]; exact h
theorem swap_xor {x a b : Nat} (h : x = a ^^^ b) : x = b ^^^ a := by rw [Nat.xor_comm]; exact h

/-- An operation with exchanged operands, and the rule for its equation. -/
private def swapped (e : Expr) : Option (Expr × Name) := do
  let turn (e : Expr) := match e with
    | .app (.app f a) b => .app (.app f b) a
    | e => e
  if let some (x,m) := bin? e ``HMod.hMod then
    let rule ← if (bin? x ``HAdd.hAdd).isSome then some ``swap_add
      else if (bin? x ``HMul.hMul).isSome then some ``swap_mul else none
    return (mkNatMod (turn x) m,rule)
  if let .app c y := e then
    if e.isAppOfArity ``ite 5 && lit? (e.getArg! 3) == some 0 then
      let (x,m) ← bin? y ``HMod.hMod
      let (d,z) ← eq? (e.getArg! 1)
      guard (d == m && lit? z == some 0 && (bin? x ``HMul.hMul).isSome)
      return (.app c (mkNatMod (turn x) m),``swap_mulmod)
  if (bin? e ``HAnd.hAnd).isSome then return (turn e,``swap_and)
  if (bin? e ``HOr.hOr).isSome then return (turn e,``swap_or)
  if (bin? e ``HXor.hXor).isSome then return (turn e,``swap_xor)
  none

/-- A remainder as that of a product with 1. When a factor is chosen among constants and is 1, no product
is left of the operation. -/
private def single (e : Expr) : Option (Expr × Name) := do
  let (x,m) ← bin? e ``HMod.hMod
  guard (bin? x ``HMul.hMul).isNone
  return (mkNatMod (mkNatMul x (mkNatLit 1)) m,``times_one)

/-- The value of a term without variables. -/
private partial def ground? (e : Expr) : Option Nat := do
  if let some n := lit? e then return n
  if e.isConstOf ``EVM.modulus then return EVM.modulus
  for (f,op) in [(``HAdd.hAdd,Nat.add),(``HSub.hSub,Nat.sub),(``HMul.hMul,Nat.mul)] do
    if let some (a,b) := bin? e f then return op (← ground? a) (← ground? b)
  none

/-- First-order matching up to the notation of literals, flags and `>`. -/
private partial def unify (p e : Expr) : MetaM Bool := do
  let p ← instantiateMVars p
  if let .mvar m := p then
    unless ← isDefEq (← m.getType) (← inferType e) do return false
    m.assign e
    return true
  if p == e then return true
  if let some a := lit? p then return lit? e == some a
  if modulusPred p then return modulusPred e || lit? e == some (EVM.modulus-1)
  -- the code can hold the sum of two constants
  if let some n := lit? e then
    if let some k := ground? p then return k == n
    -- also when one of them is an input of the sequence, such as the high word of a number that has only one
    if let some (a,b) := bin? p ``HAdd.hAdd then
      if let some k := ground? b then return k ≤ n && (← unify a (mkNatLit (n-k)))
  if p.isAppOfArity ``EVM.flag 2 && e.isAppOfArity ``ite 5 then
    if lit? (e.getArg! 3) == some 1 && lit? (e.getArg! 4) == some 0 then
      -- the instances only for the same test: comparing those of two different ones can count down a large literal
      unless ← unify (p.getArg! 0) (e.getArg! 1) do return false
      return ← isDefEq (p.getArg! 1) (e.getArg! 2)
  let e := match e with
    | .app (.app (.app (.app (.const ``GT.gt us) t) _) a) b =>
      mkApp4 (mkConst ``LT.lt us) t Nat.mkInstLT b a
    | e => e
  let (f,g) := (p.getAppFn,e.getAppFn)
  unless f.isConst && g.isConst && f.constName! == g.constName! do return false
  let (as,bs) := (p.getAppArgs,e.getAppArgs)
  unless as.size == bs.size do return false
  let info ← getFunInfoNArgs f as.size
  for i in [0:as.size] do
    unless info.paramInfo[i]!.isInstImplicit || info.paramInfo[i]!.isDecInst do
      unless ← unify as[i]! bs[i]! do return false
  for i in [0:as.size] do
    if info.paramInfo[i]!.isInstImplicit || info.paramInfo[i]!.isDecInst then
      unless ← isDefEq as[i]! bs[i]! do return false
  return true

/-- Equations of the context: variable, operation, proof. -/
abbrev Code := VarMap (Expr × Expr)

structure Found where
  term : Expr
  value : Expr
  proof : Expr
  /-- Conditions that remain to be proved. -/
  sides : List MVarId
  /-- Variables whose equations belong to the sequence. -/
  used : List FVarId

theorem flag_no {p : Prop} [Decidable p] (h : ¬p) : 0 = EVM.flag p := by rw [EVM.flag, ite_eq_right h]
theorem flag_yes {p : Prop} [Decidable p] (h : p) : 1 = EVM.flag p := by rw [EVM.flag, ite_eq_left h]

/-- An operation of which only its value `n` is left, because the facts decide a test: a proof of `n = p`, and the condition
that remains if `p` is the test itself. The facts can say that a number is below `2^128`, and then the first operations of
a root are gone. -/
private def folded (n : Nat) (p : Expr) : MetaM (Option (Expr × List MVarId)) := do
  let p ← instantiateMVars p
  let value (p : Expr) := do
    let p ← instantiateMVars p
    return some (← mkExpectedTypeHint (← mkEqRefl (mkNatLit n)) (mkNatEq (mkNatLit n) p),[])
  if let .app (.app (.const ``EVM.flag _) c) d := p then
    unless n ≤ 1 do return none
    let side ← mkFreshExprSyntheticOpaqueMVar (if n = 0 then mkNot c else c)
    return some (mkApp3 (mkConst (if n = 0 then ``flag_no else ``flag_yes)) c d side,[side.mvarId!])
  if let some (t,_) := bin? p ``HMod.hMod then
    let some (t,k) := bin? t ``HShiftLeft.hShiftLeft | return none
    let some k := lit? k | return none
    unless n = 0 || k < 256 && n = 2^k do return none
    unless ← unify t (mkNatLit (if n = 0 then 0 else 1)) do return none
    return ← value p
  if let some (a,b) := bin? p ``HOr.hOr then
    unless n = 0 do return none
    unless (← unify a (mkNatLit 0)) && (← unify b (mkNatLit 0)) do return none
    return ← value p
  return none

/-- Matches the equations of one sequence from the last to the first. The result has the variables whose equations belong to
the sequence, and the conditions of operations that are `folded`, if `folds` allows them. -/
partial def follow (code : Code) (fuel : IO.Ref Nat) (folds : Bool) :
    List (MVarId × Expr × Expr) → List FVarId → List MVarId → MetaM (Option (List FVarId × List MVarId))
  | [],used,sides => return some (used,sides)
  | (h,x,p)::rest,used,sides => do
    if (← fuel.get) = 0 then return none
    fuel.modify (· - 1)
    let x ← instantiateMVars x
    if x.isMVar then
      -- only a test that is folded has read this word
      let p ← instantiateMVars p
      if sides.isEmpty || p.hasExprMVar then return none
      x.mvarId!.assign p
      h.assign (← mkEqRefl p)
      return ← follow code fuel folds rest used sides
    let (e,pf,used) ← match x with
      | .fvar v => match code.get? v with
        | some (e,pf) => pure (e,pf,v::used)
        | none => return none
      | _ => pure (x,← mkEqRefl x,used)
    let s ← saveState
    if ← unify p e then
      h.assign pf
      if let some r ← follow code fuel folds rest used sides then return some r
    s.restore
    if let (true,some n) := (folds,lit? e) then
      if let some (same,more) ← folded n p then
        h.assign (← mkAppM ``Eq.trans #[pf,same])
        if let some r ← follow code fuel folds rest used (sides ++ more) then return some r
      s.restore
    for (e',rule) in (swapped e).toList ++ (single e).toList do
      if ← unify p e' then
        h.assign (← mkAppM rule #[pf])
        if let some r ← follow code fuel folds rest used sides then return some r
      s.restore
    return none

/-- One sequence with the result `e`. -/
private def matchOne (code : Code) (rule : Name) (e : Expr) : MetaM (Option Found) := do
  let c ← mkConstWithFreshMVarLevels rule
  let (ms,_,concl) ← forallMetaTelescope (← inferType c)
  let some (_,x,value) := concl.eq? | throwError "{rule}: the conclusion is not an equation"
  let mut eqs := []
  let mut sides := []
  for m in ms do
    let t ← inferType m
    if ← isProp t then
      match t.eq? with
      | some (_,l,r) => if l.isMVar then eqs := (m.mvarId!,l,r) :: eqs else sides := sides ++ [m.mvarId!]
      | none => sides := sides ++ [m.mvarId!]
  unless ← unify x e do return none
  let some (used,more) ← follow code (← IO.mkRef 400) true eqs [] [] | return none
  return some ⟨e,← instantiateMVars value,mkAppN c ms,sides ++ more,used⟩

/-- All sequences inside a term, inner ones first. -/
def findSequences (code : Code) (e : Expr) : MetaM (Array Found) := do
  let mut out := #[]
  for t in subterms e do
    let rules := if (bin? t ``HMod.hMod).any (fun (_,m) => lit? m == some EVM.modulus) then sequences
      else if t.isAppOfArity ``ite 5 && (bin? (t.getArg! 4) ``HMod.hMod).any
          (fun (x,_) => (bin? x ``HAdd.hAdd).isSome) then [``Math.Exact.remainderSum]
      else []
    unless rules.isEmpty do
      let s ← saveState
      let mut hit := false
      for r in rules do
        unless hit do
          if let some f ← matchOne code r t then
            out := out.push f
            hit := true
          else s.restore
  return out
where
  subterms (e : Expr) : Array Expr := (go e ({},#[])).2
  go (e : Expr) (acc : ExprSet × Array Expr) : ExprSet × Array Expr := Id.run do
    if e.hasLooseBVars || acc.1.contains e then return acc
    let mut acc := (acc.1.insert e,acc.2)
    match e with
    | .app f a => acc := go a (go f acc)
    | .mdata _ a => acc := go a acc
    | _ => return acc
    return (acc.1,acc.2.push e)

theorem undivided {s l d : Nat} (h : s = l%d) (none : l/d = 0) : s = l := by
  have := Nat.div_add_mod l d
  rw [none,Nat.mul_zero,Nat.zero_add] at this
  exact h.trans this

/-- What a division leaves of a number below the divisor is the number itself. The code divides the upper word of a number
first, also where it is known to be smaller. With a remainder in its place the two words would no longer be read as one
number. -/
def undivided? (value pf : Expr) : M (Expr × Expr) := do
  let some (l,d) := bin? value ``HMod.hMod | return (value,pf)
  let r ← normalize (mkNatDiv l d)
  unless lit? r.expr == some 0 do return (value,pf)
  return (l,← mkAppM ``undivided #[pf,← r.getProof])

/-- Proves the conditions of a match and records its value. -/
def accept (f : Found) : M Bool := do
  let types ← f.sides.toArray.mapM fun g => do instantiateMVars (← g.getType)
  let used := (types.push f.value).foldl collectFVars {}
  -- the definitions and the conditions need everything that the facts say
  renewed
  renew fun v => v.isFVar && used.visitedExpr.contains v
  let s := {← get with gathering := false}
  let divisor ← IO.mkRef none
  let ok ← quickly do
    let mut before : Array (Expr × Expr) := #[]
    for g in f.sides do
      set s
      unless ← g.isAssigned do
        -- The facts learned since the match are only in the present context. A condition may use the
        -- ones before it: that a quotient is a word needs a divisor that is not zero.
        let t ← instantiateMVars (← g.getType)
        let m ← mkFreshExprSyntheticOpaqueMVar (before.foldr (fun (p,_) t => .forallE `h p t .default) t)
        if (← solve m.mvarId! 0).isSome then
          trace[core.arith] "open condition of a sequence: {t}"
          if let some (z,d) := rel? t ``LT.lt then if lit? z == some 0 then divisor.set (some d)
          return false
        g.assign (mkAppN (← instantiateMVars m) (before.map (·.2)))
        unless (eq? t).isSome do before := before.push (t,mkMVar g)
    return true
  trace[core.arith] "the value of {f.term} is {if ok then "proved" else "not proved"}"
  if ok then
    let (value,pf) ← undivided? f.value (← instantiateMVars f.proof)
    modify fun s => {s with known := s.known.insert f.term (value,pf), touched := (s.touched.push (true,f.term)).push (false,f.term)}
    reread
  else if let some d ← divisor.get then modify fun s => {s with divisors := s.divisors.insert d}
  return ok

/-- What else is known about the value of a sequence: a root is the last number whose square is not too large. -/
def follows (g : MVarId) (f : Found) : M (Option MVarId) := do
  let_expr Math.Babylon.floor n := f.value | return some g
  let mut g := g
  let spec := mkApp (mkConst ``Math.Babylon.floor_spec) n
  for h in [mkApp (mkConst ``Math.Babylon.floor_top) n,← mkAppM ``And.left #[spec],← mkAppM ``And.right #[spec]] do
    let some g' ← g.withContext do learn g (← inferType h) h | return none
    g := g'
  return some g

/-- Whether two unknown numbers are multiplied. A choice between two values, which the code writes as a
product with a condition, does not count. -/
def product (e : Expr) : Bool :=
  let chosen (e : Expr) := e.isAppOf ``EVM.flag || e.isAppOf ``ite
  (e.find? fun e => match bin? e ``HMul.hMul with
    | some (a,b) => a.hasFVar && b.hasFVar && !chosen a && !chosen b
    | none => false).isSome

/-- Definitions `v = t` with those of the variables in `t` first, otherwise in the given order. An equation for the
words of a number (`wholes`) stands before the operations that use them. What
the tests without a product need comes before everything else: they bound the inputs, and an operation
that is learned before its bounds keeps its wrap in all that uses it. -/
partial def sorted (hyps : Array (Expr × Expr)) : Array (Expr × Expr) := Id.run do
  -- the variables behind a definition, those that it defines, and the fact
  let mut defs : VarMap (Array FVarId × Array FVarId × (Expr × Expr)) := {}
  let chosen := definitions (hyps.map (·.1))
  for (v,i) in chosen do
    if let some (_,t) := eq? hyps[i]!.1 then defs := defs.insert v ((collectFVars {} t).fvarIds,#[v],hyps[i]!)
  for (i,words) in wholes (hyps.map (·.1)) do
    if let some (_,t) := eq? hyps[i]!.1 then
      for v in words do defs := defs.insert v ((collectFVars {} t).fvarIds,words,hyps[i]!)
  let rec visit (v : FVarId) (acc : VarSet × Array (Expr × Expr)) : VarSet × Array (Expr × Expr) := Id.run do
    if acc.1.contains v then return acc
    let some (uses,own,d) := defs.get? v | return acc
    let mut acc := (own.foldl (·.insert ·) acc.1,acc.2)
    for u in uses do acc := visit u acc
    return (acc.1,acc.2.push d)
  let mut acc := ({},#[])
  for (p,_) in hyps, i in [0:hyps.size] do
    -- the number that a computed word has to be is a test as well
    let defines := match eq? p with | some (.fvar v,_) => (chosen.get? v).all (· == i) | _ => false
    if defines || (rel? p ``LT.lt).any (·.1.isFVar) || product p then continue
    let mut behind := ({},#[])
    for v in (collectFVars {} p).fvarIds do behind := visit v behind
    unless behind.2.any fun (d,_) => product d do
      for v in (collectFVars {} p).fvarIds do acc := visit v acc
  for (p,_) in hyps do
    if let some (.fvar v,_) := eq? p then acc := visit v acc
  let own := acc.2.foldl (fun m (_,h) => m.insert h) ({} : ExprSet)
  return acc.2 ++ hyps.filter fun (_,h) => !own.contains h

/-- A term whose shape shows that it is below `2^256`. -/
partial def isWord (words : VarSet) (e : Expr) : Bool := Id.run do
  if let .fvar v := e then return words.contains v
  if let some n := lit? e then return n < EVM.modulus
  if e.isAppOfArity ``EVM.flag 2 then return true
  if e.isAppOfArity ``ite 5 then return isWord words (e.getArg! 3) && isWord words (e.getArg! 4)
  if let some (a,m) := bin? e ``HMod.hMod then
    return (lit? m).any (fun n => 0 < n && n ≤ EVM.modulus) || isWord words a
  if let some (a,_) := bin? e ``HDiv.hDiv then return isWord words a
  if let some (a,b) := bin? e ``HAnd.hAnd then return isWord words a || isWord words b
  for op in [``HOr.hOr,``HXor.hXor] do
    if let some (a,b) := bin? e op then return isWord words a && isWord words b
  return false

/-- The products of which the code computes the low word and, with MULMOD, the high one, and the numbers whose high word
stands in a fact already. -/
private def longProducts (code : Code) (facts : Array Expr) : ExprSet × ExprSet := Id.run do
  let below (m : Expr) := lit? m == some (EVM.modulus-1) || modulusPred m
  let mut low : ExprSet := {}
  let mut high : ExprSet := {}
  for (_,e,_) in code do
    let some (x,m) := bin? e ``HMod.hMod | continue
    let some (a,b) := bin? x ``HMul.hMul | continue
    if lit? m == some EVM.modulus then low := (low.insert x).insert (mkNatMul b a)
    if below m then high := (high.insert x).insert (mkNatMul b a)
  let upper (e : Expr) : Option Expr := match bin? e ``HDiv.hDiv, bin? e ``HMod.hMod with
    | some (x,m), _ => if lit? m == some EVM.modulus then some x else none
    | _, some (x,m) => if below m then some x else none
    | _, _ => none
  let mut long : ExprSet := {}
  for p in facts do
    for e in heads (fun e => (upper e).isSome) p do
      if let some x := upper e then long := long.insert x
  return (low.filter high.contains,long)

/-- Learns the hypotheses: every operation after those it uses, and every other fact as soon as its
variables are defined, with those that have several cases last. The steps of a sequence are left out, unless something else uses them. A hypothesis waits for the others if the conditions of its sequences do not hold yet. `later` are
statements that the caller reads afterwards, next to the goal. -/
def learnAll (g : MVarId) (hyps : Array (Expr × Expr)) (later : Array Expr := #[]) (names : Array (Expr × Expr) := #[]) :
    M (Option MVarId) := do
  let operation (p : Expr) := match eq? p with
    | some (.fvar _,e) => (lit? e).isNone && !e.isFVar
    | _ => false
  let hyps := sorted hyps
  let mut place : VarMap Nat := {}
  let mut slots : Array (Array (Expr × Expr)) := #[#[]]
  for (p,h) in hyps do
    if operation p then
      if let some (.fvar v,_) := eq? p then place := place.insert v slots.size
      slots := slots.push #[(p,h)]
  -- A fact with several cases comes after the plain ones at its place, which may decide the cases.
  let cases (p : Expr) := p.isAppOfArity ``Or 2 || (p.not?).any (·.isAppOfArity ``And 2) || p.isArrow
  let (split,plain) := hyps.partition fun (p,_) => cases p
  for (p,h) in plain ++ split do
    unless operation p do
      let last := (collectFVars {} p).fvarIds.foldl (fun m v => max m ((place.get? v).getD 0)) 0
      slots := slots.modify last (·.push (p,h))
  let hyps := slots.flatten
  let mut code : Code := {}
  for (p,h) in hyps do
    if let some (.fvar v,e) := eq? p then
      if (lit? e).isNone && !e.isFVar && !code.contains v then code := code.insert v (e,h)
  let equations := code
  let (halves,long) := longProducts equations (hyps.map (·.1))
  modify fun s => {s with code := equations, halves, long := long.fold (·.insert ·) s.long}
  let mut found : Array (Array Found) := #[]
  for (p,_) in hyps do found := found.push (← findSequences code p)
  let ends := #[← instantiateMVars (← g.getType)] ++ later
  let last ← ends.flatMapM fun e => findSequences code e
  for f in found.flatten ++ last do trace[core.arith] "sequence: {f.term} is {f.value}"
  -- A definition says nothing unless its variable is used. The steps of a sequence are used only
  -- where something besides the sequence reads them.
  let defines (p h : Expr) : Option FVarId := do
    let (.fvar v,_) ← eq? p | none
    let (_,h') ← code.get? v
    guard (h == h')
    return v
  let inside := (found.flatten ++ last).toList.flatMap (·.used)
  let mut kept : VarSet := {}
  -- The size of a word is no reason to keep its definition, unless it says something about it.
  let words : VarSet := hyps.foldl (init := {}) fun m (p,_) => match rel? p ``LT.lt with
    | some (.fvar v,b) => if (lit? b).any (· ≤ EVM.modulus) then m.insert v else m
    | _ => m
  let sized (p : Expr) : Option FVarId := do
    let (a,b) ← rel? p ``LT.lt
    let .fvar v := a | none
    let (e,_) ← code.get? v
    guard (lit? b == some EVM.modulus && (inside.contains v || isWord words e))
    return v
  let short (fs : Array Found) (p : Expr) := p.replace fun e => (fs.find? (·.term == e)).map (·.value)
  let uses : ExprMap (Array Found) := (hyps.zip found).foldl (init := {}) fun m ((_,h),fs) => m.insert h fs
  let mut todo := ends.map (short last)
  for (p,h) in hyps, fs in found do
    let own := match defines p h with
      | some v => fs.isEmpty || !inside.contains v
      | none => (sized p).isSome
    unless own do
      todo := todo.push (short fs p)
      for f in fs do todo := (todo.push f.value).push (← mkSides f)
  for f in last do todo := (todo.push f.value).push (← mkSides f)
  while !todo.isEmpty do
    let p := todo.back!
    todo := todo.pop
    for v in (collectFVars {} p).fvarIds do
      unless kept.contains v do
        kept := kept.insert v
        if let some (e,h) := code.get? v then
          todo := todo.push (short found.flatten e)
          for f in (uses.get? h).getD #[] do todo := (todo.push f.value).push (← mkSides f)
  modify ({· with gathering := true})
  let mut g := g
  let mut waiting := #[]
  for (p,h) in hyps, fs in found do
    if (defines p h).any (!kept.contains ·) then continue
    if (sized p).any (!kept.contains ·) then continue
    -- a part of a fact can help to read the next one, but a single comparison does not help itself
    let single := (eq? p <|> rel? p ``LT.lt <|> rel? p ``LE.le <|> (p.not?).map ((·,·) p)).isSome
    unless single do arrives p
    let mut ready := true
    for f in fs do
      if ready && !(← get).known.contains f.term then
        ready ← g.withContext (accept f)
        if ready then
          let some g' ← follows g f | return none
          g := g'
    if ready then
      let some g' ← Verify.stageOf (g.withContext do return m!"learn {← Verify.brief p}") <| learn g p h | return none
      if single then g'.withContext (arrives p)
      g := g'
    else waiting := waiting.push (p,h,fs)
  -- now with everything that the other facts say
  modify fun s => {s with gathering := false, later := #[], asked := s.later.foldl (·.erase ·) s.asked}
  renewed
  -- A name for a quotient comes after the division that computes it: with the name in its steps nobody would know them
  -- again. It comes before a division whose condition follows only with the name, such as that a part of a profit is a
  -- word when the price has two.
  unless names.isEmpty do
    let mut still := #[]
    for (p,h,fs) in waiting do
      let mut ready := true
      for f in fs do
        if ready && !(← get).known.contains f.term then
          ready ← g.withContext (accept f)
          if ready then
            let some g' ← follows g f | return none
            g := g'
      if ready then
        arrives p
        let some g' ← learn g p h | return none
        g := g'
      else still := still.push (p,h,fs)
    waiting := still
    let some g' ← settle g | return none
    g := g'
    modify ({· with shares := true})
    for (p,h) in names do
      let some g' ← learn g p h | return none
      g := g'
    renewed
    let some g' ← settle g | return none
    g := g'
  for (p,h,fs) in waiting do
    arrives p
    for f in fs do
      unless (← get).known.contains f.term do
        if ← g.withContext (accept f) then
          let some g' ← follows g f | return none
          g := g'
    let some g' ← learn g p h | return none
    g := g'
  for f in last do
    if ← g.withContext (accept f) then
      let some g' ← follows g f | return none
      g := g'
  let known := (← get).known
  let open_ := (found.flatten ++ last).filter fun f => !known.contains f.term
  modify fun s => {s with pending := open_.foldl (fun m f => f.used.foldl (·.insert ·) m) {}}
  return some g
where
  mkSides (f : Found) : MetaM Expr := do
    let mut e := mkConst ``True
    for s in f.sides do e := mkAnd (← instantiateMVars (← s.getType)) e
    return e

end Hence.Core.Tactic
