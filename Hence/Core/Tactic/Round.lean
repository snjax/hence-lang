import Hence.Core.Math.Division
import Hence.Core.Tactic.Pairs
import Hence.Core.Tactic.Close

/-!
One round of a long division, see `Math.Division`. The code finds the bit length of the divisor by a ladder of
comparisons, shifts both numbers by it and divides the halves. The search recognizes the ladder and the
shifted words. Five small goals remain, which know the other words only by name:

* the divisor is at most the rest
* the words of the estimate have the value of the estimate
* the words that the code subtracts are those of the product
* the new rest, the new quotient
-/
namespace Hence.Core.Tactic
open Lean Meta Math

private def L (n : Nat) : Expr := mkNatLit n
private def base : Expr := mkConst ``EVM.modulus

/-- All closed subterms, each of them once. -/
private partial def pieces (e : Expr) (acc : ExprSet) : ExprSet := Id.run do
  if e.hasLooseBVars || acc.contains e then return acc
  let acc := acc.insert e
  match e with
  | .app f a => return pieces a (pieces f acc)
  | .mdata _ a => return pieces a acc
  | _ => return acc

/-- Applies a rule whose premises `x = operation` list the code. `args` are the arguments that are known.
Premises that are not in the code are left as goals. -/
private def readOff (code : Code) (rule : Expr) (args : List (Name × Expr)) : MetaM (Option (Expr × List MVarId)) := do
  let s ← saveState
  let t ← inferType rule
  let (ms,_,_) ← forallMetaTelescope t
  let names := (← forallTelescope t fun xs _ => xs.mapM fun x => x.fvarId!.getUserName)
  let mut eqs := []
  let mut sides := []
  for m in ms, n in names do
    if let some e := args.lookup n then
      unless ← isDefEq m e do s.restore; return none
  for m in ms do
    if ← m.mvarId!.isAssigned then continue
    let t ← inferType m
    if ← isProp t then
      match t.eq? with
      | some (_,l,r) => if l.isMVar then eqs := (m.mvarId!,l,r) :: eqs else sides := m.mvarId! :: sides
      | none => sides := m.mvarId! :: sides
  let some _ ← follow code (← IO.mkRef 400) false eqs [] [] | s.restore; return none
  return some (← instantiateMVars (mkAppN rule ms),sides)

/-- `x` without the shifts by zero around it. -/
private partial def unshifted (e : Expr) : Expr :=
  if let some (x,d) := bin? e ``HShiftRight.hShiftRight then if lit? d == some 0 then unshifted x else e else e

/-- The steps of a ladder that ends in `o`: the number of rungs, the word, and a proof of `Climbed`. If the word is
known to be small, the first rungs find nothing, and only shifts by zero are left of them. -/
private def ladder? (code : Code) (o : Expr) : MetaM (Option (Nat × Expr × Expr)) := do
  let done (j : Nat) (p : Expr) : MetaM (Option (Nat × Expr × Expr)) := do
    let x := unshifted (← inferType p).appArg!
    return some (j,x,← mkExpectedTypeHint p (mkApp3 (mkConst ``Shift.Climbed) (L j) o x))
  if let some (p,[]) ← readOff code (mkConst ``Shift.rung_only) [(`o,o)] then return ← done 1 p
  let some (p,[]) ← readOff code (mkConst ``Shift.rung_last) [(`o,o)] | return none
  let mut p := p
  for j in [1:8] do
    if (lit? (← inferType p).appFn!.appArg!) == some 0 then return ← done j (← mkAppM ``Shift.rung_low #[p])
    let known := [(`j,L j),(`K,L (2^(2^j)-1)),(`rest,p)]
    let close (r : Expr × List MVarId) : MetaM Expr := do
      for m in r.2 do m.assign (← mkDecideProof (← instantiateMVars (← m.getType)))
      instantiateMVars r.1
    if let some r ← readOff code (mkConst ``Shift.rung_first) known then
      let all ← close r
      return some (j+1,(← inferType all).appArg!,all)
    let some r ← readOff code (mkConst ``Shift.rung) known | return none
    p ← close r
  return none

/-- The words of a sum `a + b*2^256 + …`, lowest first. -/
private partial def limbs (e : Expr) : Option (Array Expr) := do
  let rec summands (e : Expr) : List Expr := match bin? e ``HAdd.hAdd with
    | some (a,b) => summands a ++ summands b
    | none => [e]
  let place (e : Expr) : Option Nat := match bin? e ``HPow.hPow with
    | some (b,k) => if lit? b == some EVM.modulus then lit? k else none
    | none => (lit? e).bind fun n => if 0 < n && n = 2^n.log2 && n.log2 % 256 = 0 then some (n.log2/256) else none
  let mut out : Array (Option Expr) := #[]
  for t in summands e do
    let (i,v) := match bin? t ``HMul.hMul with
      | some (a,b) => match place a, place b with
        | some i, _ => (i,b)
        | _, some i => (i,a)
        | _, _ => (0,t)
      | none => (0,t)
    while out.size ≤ i do out := out.push none
    guard out[i]!.isNone
    out := out.set! i (some v)
  return out.map (·.getD (L 0))

/-- What is added to `x` modulo `2^256`, apart from carries. -/
private partial def addends (e : Expr) : List Expr :=
  if let some (a,m) := bin? e ``HMod.hMod then
    if lit? m == some EVM.modulus && (bin? a ``HAdd.hAdd).isSome then addends a else [e]
  else if let some (a,b) := bin? e ``HAdd.hAdd then addends a ++ addends b
  else if e.isAppOfArity ``ite 5 then [] else [e]

/-- `Σ xs[i]*2^(256*i)` -/
private def number (xs : Array Expr) : Expr :=
  (xs.zipIdx.extract 1 xs.size).foldl (init := xs[0]!) fun e (x,i) => mkNatAdd e (mkNatMul x (L (2^(256*i))))

/-- States `goal` for new variables in place of the terms `opaque_`, in a context of its own. It has the definitions
behind the goal, the facts about the same variables, and `more`. With `wide` a fact counts also if only one of its
variables is among them, such as the one that says of which number two words are the parts, and so do the facts about the
fields that these words were read from. The proof of `goal` is the second result. -/
private def focus (hyps : Array (Expr × Expr)) (opaque_ : Array Expr) (more : Array (Expr × Expr)) (goal : Expr)
    (wide := false) : MetaM (MVarId × Expr) := do
  let names := opaque_.zipIdx.map fun (e,i) => (if e.isFVar then `n else `w).appendIndexAfter i
  withLocalDeclsDND (names.map (·,mkConst ``Nat)) fun ys => do
    let sub (e : Expr) : Expr := e.replace fun t => (opaque_.findIdx? (· == t)).map (ys[·]!)
    let goal := sub goal
    let own := hyps.filter fun (p,_) => match eq? p with
      | some (v,_) => !(v.isFVar && opaque_.contains v)
      | none => true
    let all := (own ++ more).map fun (p,h) => (sub p,h)
    let mut defs : VarMap (Nat × Array FVarId) := {}
    let mut facts := #[]
    let nat (v : FVarId) : MetaM Bool := return (← v.getType).isConstOf ``Nat
    for ((p,_),i) in all.zipIdx do
      match eq? p with
      | some (.fvar v,t) =>
        let vs := (collectFVars {} t).fvarIds
        -- A word that was read from storage has no number behind it. It is free, and conditions on it count.
        if defs.contains v || vs.contains v || !(← vs.anyM nat) then facts := facts.push i else defs := defs.insert v (i,vs)
      | _ => facts := facts.push i
    -- The variables behind some others, with the numbers of their definitions.
    let behind (from_ : Array FVarId) : VarSet × Ordered.Set Nat := Id.run do
      let mut seen : VarSet := {}
      let mut used : Ordered.Set Nat := {}
      let mut todo := from_
      while !todo.isEmpty do
        let v := todo.back!
        todo := todo.pop
        if seen.contains v then continue
        seen := seen.insert v
        if let some (i,vs) := defs[v]? then
          used := used.insert i
          todo := todo ++ vs
      return (seen,used)
    let given_ := (List.range all.size).filter (own.size ≤ ·)
    let mut (seen,used) := behind (given_.foldl (fun s i => collectFVars s all[i]!.1) (collectFVars {} goal)).fvarIds
    used := given_.foldl (·.insert ·) used
    let mut sizes := #[]
    -- The facts with one of the variables bring others, and the bounds of those count too.
    for one in if wide then [true,false] else [false] do
      let start := seen
      for i in facts do
        let p := all[i]!.1
        if let some (.fvar v,_) := rel? p ``LT.lt then
          if defs.contains v then sizes := sizes.push (i,v); continue
        let (vs,ds) := behind (collectFVars {} p).fvarIds
        let free ← vs.toList.filterM fun v => return !defs.contains v && (← nat v)
        if !free.isEmpty && (if one then free.any start.contains else free.all start.contains) then
          used := ds.fold (·.insert ·) (used.insert i)
          seen := vs.fold (·.insert ·) seen
    for (i,v) in sizes do if seen.contains v then used := used.insert i
    let fields (p : Expr) : MetaM (List Expr) := (pieces p {}).toList.filterM fun e => do
      if e.isApp && e.getAppFn.isFVar then return (← inferType e).isConstOf ``Nat else return false
    -- A field that shares its slot stands in the code itself, and no word has its value. Its size counts like that of a word.
    let mut large : ExprMap (Nat × Nat) := {}
    for i in facts do
      if let some (x,m) := rel? all[i]!.1 ``LT.lt then
        if let some m := lit? m then
          if x.isApp && x.getAppFn.isFVar && (large[x]?).all (m < ·.1) then large := large.insert x (m,i)
    unless large.isEmpty do
      let present := used.toArray.foldl (fun s i => pieces all[i]!.1 s) (pieces goal {})
      for (x,_,i) in large.toList do if present.contains x then used := used.insert i
    -- What is known about a field alone, such as the bound of an invariant, counts if a word was read from this field.
    if wide then
      let mut read : ExprSet := {}
      for i in used.toArray do for e in ← fields all[i]!.1 do read := read.insert e
      for i in facts do
        unless used.contains i do
          let own ← fields all[i]!.1
          if !own.isEmpty && own.all read.contains && !(← (collectFVars {} all[i]!.1).fvarIds.anyM nat) then used := used.insert i
    let chosen := all.zipIdx.filterMap fun (h,i) => if used.contains i then some h else none
    withLocalDeclsDND (chosen.map fun (p,_) => (`h,p)) fun hs => do
      let mut vars := collectFVars {} goal
      for (p,_) in chosen do vars := collectFVars vars p
      let ys' := ys.filter fun y => vars.fvarSet.contains y.fvarId!
      -- the other variables, with those in their types
      let mut todo := vars.fvarIds.filter fun v => !ys.contains (.fvar v)
      let mut old : VarSet := {}
      while !todo.isEmpty do
        let v := todo.back!
        todo := todo.pop
        if old.contains v then continue
        old := old.insert v
        todo := todo ++ (collectFVars {} (← instantiateMVars (← v.getType))).fvarIds
      let lctx ← getLCtx
      let olds := (old.toArray.qsort fun a b => (lctx.get! a).index < (lctx.get! b).index).map Expr.fvar
      let t ← mkForallFVars (olds ++ ys' ++ hs) goal
      let m ← mkFreshExprMVarAt {} {} t .syntheticOpaque
      let terms := ys'.map fun y => opaque_[ys.findIdx? (· == y) |>.get!]!
      let (_,g) ← m.mvarId!.introNP (olds.size+ys'.size+hs.size)
      -- The new goal stays a lemma. Put into its proof, the terms would lose their names again, and the kernel
      -- would try to compute them.
      return (g,.app (.lam `lemma t (mkAppN (.bvar 0) (olds ++ terms ++ chosen.map (·.2))) .default) m)

/-- A variable with a literal that a fact bounds it by, and the proof of `v ≤ n`. -/
private def limit? : Expr × Expr → Option (Expr × Expr × Expr)
  | (p,h) => do
    if let some (v,n) := rel? p ``LE.le then
      guard (v.isFVar && (lit? n).isSome)
      return (v,L (← lit? n),h)
    let (v,n) ← rel? p ``LT.lt
    let n ← lit? n
    guard (v.isFVar && 0 < n)
    return (v,L (n-1),mkApp3 (mkConst ``Nat.le_of_lt_succ) v (L (n-1)) h)

/-- The word that is subtracted from `x` in the code `e`. -/
private def subtracted (x e : Expr) : Option Expr := do
  let t ← e.find? fun t => match (bin? t ``HSub.hSub).bind fun (a,_) => bin? a ``HAdd.hAdd with
    | some (y,m) => y == x && lit? m == some EVM.modulus
    | none => false
  return (← bin? t ``HSub.hSub).2

/-- The rule for a round. `none` if the goal is not one. `prove` can join the words of a number, which helps
wherever a number is divided. -/
def divisionRound (g : MVarId) (prove : MVarId → Bool → MetaM (Option Open)) : MetaM (Option (Option Open)) := g.withContext do
  let goal ← instantiateMVars (← g.getType)
  let_expr And inv less := goal | return none
  unless inv.isAppOfArity ``Division.Inv 4 && (rel? less ``LT.lt).any (·.2.isAppOfArity ``Division.left 2) do return none
  let stop (why : String) : MetaM (Option (Option Open)) := return some (some ⟨g,s!"round of a long division: {why}"⟩)
  let mut hyps := #[]
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      if ← isFact d.type then hyps := hyps.push (← instantiateMVars d.type,d.toExpr)
  let #[a,b,q',r'] := inv.getAppArgs | return none
  let some (p,h) := hyps.find? fun (p,_) => p.isAppOfArity ``Division.Inv 4 && p.getArg! 0 == a && p.getArg! 1 == b
    | stop "no invariant for the state before"
  let (q,r) := (p.getArg! 2,p.getArg! 3)
  let (some bs,some rs,some qs,some qs') := (limbs b,limbs r,limbs q,limbs q') | stop "a number is not a sum of words"
  let some x := bs[1]? | stop "the divisor has one word"
  let mut code : Code := {}
  for (p,h) in hyps do
    if let some (.fvar v,e) := eq? p then
      if (lit? e).isNone && !e.isFVar && !code.contains v then code := code.insert v (e,h)
  let all := (hyps.push (goal,goal)).foldl (fun s (p,_) => pieces p s) {}
  -- A word may have got a name.
  let said (w : Expr) : Expr := match w with
    | .fvar v => ((code.get? v).map (·.1)).getD w
    | w => w
  -- The ladder and the distance of the shifts.
  let mut found := none
  for t in all.toArray do
    if found.isSome then break
    let some (u,m) := bin? t ``HMod.hMod | continue
    let some (one,o) := bin? u ``HAdd.hAdd | continue
    unless lit? m == some EVM.modulus && lit? one == some 1 do continue
    let some (n,y,climbed) ← ladder? code o | continue
    if y == x then found := some (n,t,climbed)
  let word (e : Expr) : Expr := mkNatLT e base
  let ask (opaque_ : Array Expr) (more : Array (Expr × Expr)) (goal : Expr) (join := true) (wide := false) :
      MetaM (Except Open Expr) := do
    let (m,pf) ← focus hyps opaque_ more goal wide
    match ← prove m join with
    | some o => return .error o
    | none => return .ok (← instantiateMVars pf)
  let known := (bs ++ rs ++ qs).toList.eraseDups.toArray.filter fun e => (lit? e).isNone
  let direct (e : Expr) : MetaM (Option Expr) := do
    if let some (_,h) := hyps.find? fun (p,_) => (rel? p ``LT.lt).any fun (v,m) => v == e && lit? m == some EVM.modulus then
      return some (← mkExpectedTypeHint h (word e))
    if let some (x,m) := bin? e ``HMod.hMod then
      if lit? m == some EVM.modulus then
        return some (← mkExpectedTypeHint (← mkAppM ``Nat.mod_lt #[x,← mkDecideProof (mkNatLT (L 0) base)]) (word e))
    return none
  -- `e < 2^256` for each of the words, from the sizes of the variables in it.
  let measure (ws : Array Expr) : MetaM (Except Open (Array (Expr × Expr))) := do
    let mut out := #[]
    for e in ws do
      if (lit? e).isSome then continue
      if let some h ← direct e then out := out.push (word e,h); continue
      let vs := (collectFVars {} e).fvarIds.map Expr.fvar
      let near ← vs.filterMapM fun v => return (← direct v).map fun h => (word v,h)
      match ← ask (vs.filter fun v => near.any (·.1 == word v)) near (word e) with
      | .ok pf => out := out.push (word e,pf)
      | .error o => return .error o
    return .ok out
  let .ok sizes ← measure known | stop "the size of a word"
  let small (e : Expr) : MetaM Expr := match sizes.find? (·.1 == word e) with
    | some (_,h) => return h
    | none => mkDecideProof (word e)
  -- The fact can be about `x`, about the numbers behind it, or about a number that these are the words of.
  let about (goal : Expr) : MetaM (Except Open Expr) := do
    let state ← saveState
    if let .ok pf ← ask #[x] #[] goal then return .ok pf
    state.restore
    if let .ok pf ← ask #[] #[] goal then return .ok pf
    state.restore
    ask #[] #[] goal (wide := true)
  let pos ← match ← about (mkNatLT (L 0) x) with
    | .ok pf => pure pf
    | .error o => return some (some o)
  -- The distance `s` of the shifts, the power of two, and what is known about them.
  let distance : MetaM (Option (Expr × Expr × Expr)) := do
    let some (n,t,climbed) := found | do
      let .ok lt ← ask #[] #[] (mkNatLT x (L 2)) | return none
      return some (L 1,L 2,← mkAppM ``Shift.Length.carry #[pos,lt])
    let named := hyps.findSome? fun (p,h) => (eq? p).bind fun (v,e) => if v.isFVar && e == t then some (v,h) else none
    let (s,hs) := named.getD (t,← mkEqRefl t)
    let top := L (2^(2^n))
    let lt ← if n = 8 then small x else do
      let .ok pf ← about (mkNatLT x top) | return none
      pure pf
    let power := mkNatPow (L 2) (mkNatAdd (← mkAppM ``Nat.log2 #[x]) (L 1))
    let fits ← mkDecideProof (mkNatLE (L n) (L 8))
    let len ← mkAppM ``Shift.length #[climbed,hs,pos,lt,fits]
    return some (s,power,← mkExpectedTypeHint len (← mkAppM ``Shift.Length #[x,s,power]))
  let some (s,power,len) ← distance | stop "the bit length of the divisor's high word is not recognized"
  -- The shifted words of both numbers.
  -- Linear facts about sums of words, whatever the words are.
  let plain (p : Expr) : MetaM Expr := do
    let used := known.filter fun w => (p.find? (· == w)).isSome
    let pf ← withLocalDeclsDND (used.map fun _ => (`w,mkConst ``Nat)) fun ys => do
      let sub (e : Expr) : Expr := e.replace fun t =>
        if let some k := (bin? t ``HPow.hPow).bind (fun (b,k) => if b == base then lit? k else none) then some (L (EVM.modulus^k))
        else if t == base then some (L EVM.modulus) else (used.findIdx? (· == t)).map (ys[·]!)
      withLocalDeclsDND (ys.map fun y => (`h,mkNatLT y (L EVM.modulus))) fun hs => do
        let some h ← omega? hs.toList (sub p) | throwError "the words of a number do not fit: {sub p}"
        mkLambdaFVars (ys ++ hs) h
    mkExpectedTypeHint (mkAppN pf (used ++ (← used.mapM small))) p
  let shifted (N : Expr) (ws : Array Expr) : MetaM (Array Expr × Array (Expr × Expr)) := do
    let S := mkNatDiv N power
    let mut terms := #[]
    let mut eqs := #[]
    for e in all.toArray do
      if (bin? e ``HOr.hOr).isSome then
        for i in [0:ws.size-1] do
          let rule ← mkAppM ``Shift.Length.words #[len]
          let some (pf,sides) ← readOff code rule [(`lo,ws[i]!),(`hi,ws[i+1]!),(`w,e)] | continue
          for m in sides do m.assign (← small ws[i]!)
          let pf ← instantiateMVars pf
          let two := mkNatPow base (L 2)
          let pair := mkNatAdd (mkNatMul ws[i+1]! base) ws[i]!
          let (value,pf) ← if i = 0 then do
              let hN ← plain (mkNatEq (mkNatMod N two) pair)
              pure (mkNatMod S base,← mkAppM ``Shift.Length.first #[len,pf,hN])
            else do
              let K := mkNatPow base (L i)
              let hN ← plain (mkNatEq (mkNatMod (mkNatDiv N K) two) pair)
              pure (mkNatMod (mkNatDiv S K) base,← mkAppM ``Shift.Length.middle #[len,pf,hN])
          terms := terms.push e
          eqs := eqs.push (mkNatEq e value,pf)
          break
      else if let some (w,d) := bin? e ``HShiftRight.hShiftRight then
        if d == s && w == ws.back! then
          let K := mkNatPow base (L (ws.size-1))
          let hN ← plain (mkNatEq (mkNatDiv N K) w)
          terms := terms.push e
          eqs := eqs.push (mkNatEq e (mkNatDiv S K),← mkAppM ``Shift.Length.highest #[len,← mkEqRefl e,hN])
    return (terms,eqs)
  let (rt,re) ← if found.isNone then pure (#[],#[]) else shifted r rs
  let (bt,be) ← if found.isNone then pure (#[],#[]) else shifted b bs
  -- A shift by a literal needs no recognition.
  let fixed := found.isNone
  if !fixed && (rt.isEmpty || bt.isEmpty) then return ← stop s!"the shifted words of the {if bt.isEmpty then "divisor" else "remainder"} are not recognized"
  let (R,B) := (mkNatDiv r power,mkNatDiv b power)
  let high ← plain (mkNatLE (mkNatMul x base) b)
  let top ← plain (mkNatLT b (mkNatMul (mkNatAdd x (L 1)) base))
  let wide : MetaM (Expr × Expr) := do
    let half := L (2^(256*rs.size-1))
    return (half,← plain (mkNatLT r (mkNatMul (L 2) half)))
  -- The rest is at most the dividend. The code leaves out bits that this bound makes zero, such as the high bits of
  -- the last word in a product with a sum.
  let most ← (hi a).run' {above := (hyps.filterMap limit?).foldl (fun m (v,t,h) => m.insert v ((m.getD v #[]).push (t,h))) {}}
  let (half,under) ← match most with
    | some (K,le) =>
      if K.log2 < 256*rs.size-1 then
        let half := L (2^K.log2)
        pure (half,← mkAppM ``Division.Inv.within #[h,le,← mkDecideProof (mkNatLT (L K) (mkNatMul (L 2) half))])
      else wide
    | none => wide
  let bounds := #[(mkNatLT R half,← mkAppM ``Shift.Length.half #[len,under]),
    (mkNatLE (mkNatPow (L 2) (L 255)) B,← mkAppM ``Shift.Length.lead #[len,high]),
    (mkNatLT B base,← mkAppM ``Shift.Length.fits #[len,top])]
  -- The estimate: what the code adds to the quotient.
  let es := qs'.zipIdx.map fun (w,i) => match (addends (said w)).filter fun t => t != qs.getD i (L 0) with
    | [e] => e
    | _ => L 0
  let E := number es
  let Q := mkNatDiv (mkNatDiv R (L 2)) (mkNatAdd (mkNatDiv B (L 2)) (L 1))
  let zero := mkNatEq Q (L 0)
  let value ← mkAppOptM ``EVM.flag #[zero,none]
  let he ← match ← ask (if fixed then known else #[R,B] ++ rt ++ bt) (if fixed then sizes ++ bounds else re ++ be ++ bounds)
      (mkNatEq E (mkNatAdd value Q)) with
    | .ok pf => pure pf
    | .error o => return some (some o)
  let opaque_ := (es ++ known).toList.eraseDups.toArray.filter fun e => (lit? e).isNone
  let more ← match ← ask known sizes (mkNatLE b r) with
    | .ok pf => pure pf
    | .error o => return some (some o)
  let .ok estimate ← measure es | stop "the size of the estimate"
  let fits ← mkAppM ``Division.estimate_fits #[len,more,he]
  let total ← mkAppM ``Division.estimate_total #[len,more,he,h]
  let context := sizes ++ estimate ++ #[(← inferType fits,fits)]
  let some ls := limbs r' | stop "a number is not a sum of words"
  let ls := ls.zipIdx.map fun (w,i) => (subtracted (rs.getD i (L 0)) (said w)).getD (L 0)
  let .ok minus ← measure ls | stop "the size of the product"
  -- The code can multiply by the factors of the divisor instead of its words. Then it matters what the words are.
  let used := Id.run do
    let mut seen : ExprSet := {}
    let mut todo := ls
    while !todo.isEmpty do
      let e := todo.back!
      todo := todo.pop
      if seen.contains e then continue
      seen := seen.insert e
      -- The estimate has a name here, so it does not matter that it depends on the divisor.
      if opaque_.contains e then continue
      match e with
      | .app f a => todo := (todo.push f).push a
      | .mdata _ a => todo := todo.push a
      | .fvar v => if let some (d,_) := code.get? v then todo := todo.push d
      | _ => pure ()
    return seen
  let opaqueHere := opaque_.filter fun w => !bs.contains w || used.contains w
  let hl ← match ← ask opaqueHere context (mkNatEq (number ls) (mkNatMul E b)) false with
    | .ok pf => pure pf
    | .error o => return some (some o)
  let low ← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.le_of_eq #[hl],fits]
  let hr ← match ← ask ((ls ++ known).toList.eraseDups.toArray.filter fun e => (lit? e).isNone) (sizes ++ minus ++ #[(← inferType low,low)])
      (mkNatEq r' (mkNatSub r (number ls))) false with
    | .ok pf => mkEqTrans pf (← mkCongrArg (.lam `n (mkConst ``Nat) (mkNatSub r (.bvar 0)) .default) hl)
    | .error o => return some (some o)
  -- The new quotient has to fit in its words. For that only the size of the dividend counts, and the dividend can be the
  -- result of a long calculation. So it is a number with a bound at first, and what it is comes only if that fails.
  let last := context ++ #[(← inferType total,total),(mkNatLT (L 0) x,pos)]
  let next := mkNatEq q' (mkNatAdd q E)
  let state ← saveState
  let quick ← match most with
    | some (K,le) =>
      match ← ask (opaque_.push a) (last.push (mkNatLE a (L K),le)) next with
      | .ok pf => pure (some pf)
      | .error _ => do state.restore; pure none
    | none => pure none
  let hq ← if let some pf := quick then pure pf else match ← ask opaque_ last next with
    | .ok pf => pure pf
    | .error _ => do
      state.restore
      -- The quotient can fit a word because of the numbers that the words are parts of, as in `(a+u)*n/(b+u)` with `a ≤ b`.
      let nonzero ← mkAppM ``Nat.lt_of_lt_of_le #[← mkAppM ``Nat.mul_pos #[pos,← mkDecideProof (mkNatLT (L 0) base)],high]
      let share ← mkAppM ``Division.estimate_share #[len,more,he,nonzero,h]
      match ← ask (es.toList.eraseDups.toArray.filter fun e => (lit? e).isNone) (last.push (← inferType share,share))
        (mkNatEq q' (mkNatAdd q E)) (wide := true) with
      | .ok pf => pure pf
      | .error o => return some (some o)
  g.assign (← mkAppM ``Division.round_words #[len,high,more,he,h,hr,hq])
  return some none

end Hence.Core.Tactic
