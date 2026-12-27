import Hence.Core.Spec.Tally
import Hence.Core.Spec.Export
import Hence.Core.Spec.Move
import Hence.Core.Exec.Tactic
import Hence.Core.Tactic.Trust

/-!
The engine for properties. It follows a method step by step and leaves one
condition over numbers for each claim and each commit. The result is a proof of
`Spec.Fulfils` that the kernel checks, so nothing here has to be trusted.

Facts are hypotheses. New ones are called `raw` until `learn` has turned them
into plain arithmetic. A fact that is too large for the simplifier is `lost`:
it stays unused, and numbers that break a claim are not reported without it.
-/
namespace Hence.Core.Prove
open Lean Meta Elab Tactic
open Spec hiding Expr
open Verify (simpFact simpTerm simpGoal scatter pieces dead? linear lists Share shares unequal)

deriving instance ToExpr for Claim
deriving instance ToExpr for Tally

/-- A claim that was not proved, with the numbers that break it if some were found. -/
structure Open where
  entry : String
  /-- The lines of the claim and of the last step before the commit. -/
  claim : Nat
  line : Nat
  /-- Values of the call, and entries of tables before and after it. -/
  example? : Option (List (String × Nat) × List (String × Option Nat × Option Nat))
  text : String
  deriving Inhabited

structure Job where
  spec : Core.Spec
  claims : List Claim
  entry : String
  first : Bool
  /-- Whether answers obey the assumptions about the contracts that give them. -/
  laws : Bool
  /-- What each commit has to keep in place of the claims about changes. -/
  tally? : Option Tally := none

/-- One claim after one commit: `s` is the state before it and `t` the state after it. -/
structure Commit where
  job : Job
  line : Nat
  claim : Claim
  s : Expr
  t : Expr

/-- What is known about an entry after a walk through it. -/
structure Found where
  opens : Array Open := #[]
  /-- Conditions without a counterexample so far. Proving them can take long, so it comes last. -/
  later : Array (Commit × MVarId) := #[]

abbrev M := StateRefT Found TacticM

private def put (g : MVarId) (proof : Expr) (name : Name := `raw) : MetaM MVarId := g.withContext do
  return (← (← g.assert name (← instantiateMVars (← inferType proof)) proof).intro1P).2

private def more : List Name := lists ++ [``Tally.named,``Frame.eval,``Frame.evalAll,``Change.eval,``Slot.accepts,
  ``Wire.carries,``Rule.Holds,``State.empty,``lawful,``Trust.Obeyed,``Slotted,``Suits,``Choice.Picks,
  ``keysFit,``Spec.Expr.adds,``yes_some,``yes_none,``yes_ite,``off_one,``on_one,``and_assoc,``exists_and_left]

/-- Decided equations between keys. They compute which updates meet. -/
private def keyFacts (g : MVarId) : MetaM (Array Expr) := g.withContext do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if d.type.isAppOfArity ``Not 1 && d.type.appArg!.isAppOfArity ``Eq 3 then
      out := out ++ #[d.toExpr,← mkAppM ``Ne.symm #[d.toExpr]]
    else if d.userName == `same then out := out.push d.toExpr
  return out

/-- Facts by the name of their predicate and one of its arguments. -/
private def find (g : MVarId) (head : Name) (arg? : Option Expr := none) : MetaM (Option Expr) := g.withContext do
  for d in ← getLCtx do
    if !d.isImplementationDetail && d.type.isAppOf head then
      if arg?.all d.type.getAppArgs.contains then return some d.toExpr
  return none

/-- An equation with a variable on one side removes the variable. Only a number that is longer than
    a name keeps its own, so that it is written once and not at each of its uses. -/
private partial def merge (g : MVarId) : MetaM MVarId := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_,a,b) := d.type.eq? | continue
    for (x,y,symm) in [(b,a,true),(a,b,false)] do
      let .fvar id := x | continue
      if y.containsFVar id then continue
      let type ← id.getType
      if type.isConstOf ``Nat && !brief y then continue
      if type.isConstOf ``Ctx || (← whnf type).isForall then continue
      if let some (_,g) ← observing? (substCore g d.fvarId (symm := symm) (clearH := true)) then
        return ← merge g
  return g

/-- Two keys are equal by `h`. If neither is a variable, as with two fields that hold an address, one is replaced
    by the other everywhere. Otherwise the updates would keep both, and nobody could tell that they meet. -/
private def join (g : MVarId) (h : FVarId) : MetaM MVarId := g.withContext do
  let some (_,a,b) := (← instantiateMVars (← h.getType)).eq? | return g
  if a.isFVar || b.isFVar then return ← merge g
  -- What the caller is called says more than a field.
  let field := fun (e : Expr) => e.getAppFn.isFVar
  let (out,stays) := if field a then (a,b) else (b,a)
  -- A key that occurs in the other one stays, as `left` does in the number of `!left`.
  let out := if out.occurs stays then stays else out
  let hyps := (← getLCtx).foldl (init := #[]) fun hs d => if d.isImplementationDetail then hs else hs.push d.fvarId
  -- The equation stays as a fact: what is learned later can name the replaced field again.
  let (moved,new,g) ← g.generalizeHyp #[{expr := out, xName? := some `key, hName? := some `same}] hyps
  let .fvar h := moved.get h | throwError "join"
  let some key := new[0]? | throwError "join"
  let symm := (← g.withContext do h.getType >>= instantiateMVars).eq?.any (·.2.2 == .fvar key)
  merge (← substCore g h (symm := symm) (clearH := true)).2

/-- A list that is written out, after joining the parts it was made of. -/
private partial def listOf (e : Expr) : MetaM (List Expr) := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``List.nil,_) => return []
  | (``List.cons,#[_,a,rest]) => return a :: (← listOf rest)
  | _ => throwError "not a finite list{indentExpr e}"

private def nat : Expr := .const ``Nat []
private def nats : Expr := mkApp (.const ``List [0]) nat

/-- A fact `x = some v` about a variable `v`. If `x` always has a value, `v` disappears. -/
private def value (g : MVarId) (h : FVarId) : MetaM (Option MVarId) := g.withContext do
  let some (_,x,y) := (← instantiateMVars (← h.getType)).eq? | return none
  unless y.isAppOfArity ``Option.some 2 && y.appArg!.isFVar do return none
  let (r,proof) ← simpTerm x true more (← keyFacts g)
  unless r.isAppOfArity ``Option.some 2 do return none
  let proof ← mkAppM ``Option.some.inj #[← mkEqTrans (← mkEqSymm proof) (.fvar h)]
  let (e,g) ← (← (← g.assert `h (← inferType proof) proof).tryClear h).intro1P
  if r.appArg! == y.appArg! then return some (← g.clear e)
  return some (← merge g)

/-- The assumption about an answer, applied to its values. -/
private def law (g : MVarId) (h : LocalDecl) : MetaM (Option MVarId) := g.withContext do
  let (``Trust.Obeyed,#[trust,args,results]) := (← instantiateMVars h.type).getAppFnArgs | return none
  let trust ← whnf trust
  unless trust.isAppOfArity ``Trust.assumed 2 do return some (← g.clear h.fvarId)
  let env ← mkListLit nat ((← listOf args) ++ (← listOf results))
  let holds ← mkEq (← mkAppM ``Expr.eval #[.const ``Spec.State.empty [],.const ``nobody [],env,trust.appArg!])
    (← mkAppM ``Option.some #[mkNatLit 1])
  let proof ← mkExpectedTypeHint (← mkAppM ``obeyed_law #[h.toExpr]) holds
  return some (← (← put g proof).clear h.fvarId)

/-- The bounds of values that fit their slots. -/
private def fits (g : MVarId) (h : LocalDecl) : MetaM (Option MVarId) := g.withContext do
  let some (_,l,_) := (← instantiateMVars h.type).eq? | return none
  let (``accepts,#[slots,values]) := l.getAppFnArgs | return none
  let slots ← mkListLit (.const ``Slot []) (← listOf (← mkAppM ``flat #[slots]))
  let values ← mkListLit nat (← listOf values)
  let proof ← mkExpectedTypeHint (← mkAppM ``accepts_slotted #[h.toExpr]) (← mkAppM ``Slotted #[slots,values])
  return some (← (← put g proof).clear h.fvarId)

/-- One fact as arithmetic. `none` if it is false. -/
private def digest (g : MVarId) (h : LocalDecl) : MetaM (Option MVarId) := do
  if let some g ← value g h.fvarId then return some g
  if let some g ← law g h then return some g
  if let some g ← fits g h then return some g
  let some (h,g) ← simpFact g h.fvarId true more (← keyFacts g) | return none
  let g ← g.rename h `h
  let some g ← scatter g h | return none
  return some (← merge g)

/-- Turns every `raw` fact into arithmetic. `none` if one of them is false. -/
private partial def learn (g : MVarId) : MetaM (Option MVarId) := do
  -- the oldest first, because later ones speak about its variables
  let some h := (← g.getDecl).lctx.foldl (init := none) fun h d =>
      if h.isNone && d.userName == `raw && !d.isImplementationDetail then some d else h
    | return some g
  let old ← saveState
  let some g ← (try digest g h catch _ => do old.restore; return some (← g.rename h.fvarId `lost)) | return none
  learn g

private def simpAll (g : MVarId) : MetaM (Option MVarId) := do simpGoal g true more (← keyFacts g)

/-! ### Steps of a method -/

private def isState (e : Expr) : MetaM Bool := return (← inferType e).isConstOf ``Spec.State

/-- A field of a frame, looked up through the frames it was copied from. -/
private partial def field (i : Nat) (f : Expr) : MetaM Expr := do
  let f ← whnf f
  unless f.isAppOfArity ``Frame.mk 4 do throwError "not a frame{indentExpr f}"
  match f.getArg! i with
  | .proj _ _ g => field i g
  | v => if [``Frame.state,``Frame.logs].contains v.getAppFn.constName then field i v.appArg! else return v

/-- The frame with its lists written out. -/
private def frame (f : Expr) : MetaM Expr := do
  let env ← mkListLit nat (← listOf (← mkAppM ``Frame.env #[f]))
  let updates ← mkListLit (.const ``Update []) (← listOf (← mkAppM ``Frame.updates #[f]))
  return mkApp4 (.const ``Frame.mk []) (← field 0 f) env updates (← field 3 f)

/-- Applies the rule of a step. The flow decides all parameters. -/
private def rule (g : MVarId) (name : Name) : MetaM (List MVarId) := g.withContext do
  let goal ← instantiateMVars (← g.getType)
  let e ← mkConstWithFreshMVarLevels name
  let (ms,_,type) ← forallMetaTelescope (← inferType e)
  unless ← isDefEq type.appArg! goal.appArg! do throwError "{name} does not apply to{indentExpr goal.appArg!}"
  unless ← isDefEq type goal do throwError "{name} does not fit{indentExpr goal}"
  g.assign (← mkExpectedTypeHint (← instantiateMVars (mkAppN e ms)) goal)
  let mut out := []
  for m in ms do
    unless ← m.mvarId!.isAssigned do out := out ++ [m.mvarId!]
  return out

/-- Names for the next variables: `n` for a number, `raw` for a fact. -/
private def intros (g : MVarId) (names : List String) : MetaM MVarId := do
  let mut g := g
  let mut left := names
  repeat
    let t ← g.withContext do whnfR (← instantiateMVars (← g.getType))
    let .forallE x d .. := t | break
    let fact ← g.withContext (isProp d)
    let name ← if fact then pure `raw else match left with
      | n :: rest => do left := rest; pure (if n.isEmpty then x else .mkSimple n)
      | [] => pure x
    g := (← g.intro name).2
  return g

/-- Values of slots, each with a name and its type. -/
private partial def spread (g : MVarId) (names : List String) : MetaM MVarId := do
  let [g] ← g.applyConst ``fits_all | throwError "fits_all"
  go g names []
where
  go (g : MVarId) (rest : List String) (args : List Expr) : MetaM MVarId := do
    let t ← g.withContext do instantiateMVars (← g.getType)
    let slots ← g.withContext do whnf (t.bindingBody!.bindingDomain!.getArg! 0)
    if slots.isAppOf ``List.nil then
      let [g] ← g.applyConst ``fits_nil | throwError "fits_nil"
      return ← put g (← g.withContext do mkAppM ``args_given #[toExpr names,← mkListLit nat args]) `given
    let g ← g.replaceTargetDefEq (← g.withContext do
      let some d := t.bindingBody!.bindingDomain!.getAppFn.constName? | throwError "slots"
      let fits := mkApp2 (.const d []) slots (.bvar 0)
      return .forallE t.bindingName! t.bindingDomain!
        (.forallE t.bindingBody!.bindingName! fits t.bindingBody!.bindingBody! .default) .default)
    let [g] ← g.applyConst ``fits_cons | throwError "fits_cons"
    let (x,g) ← g.intro (match rest with | n :: _ => if n.isEmpty then `x else .mkSimple n | [] => `x)
    let (_,g) ← g.intro `raw
    go g rest.tail (args ++ [.fvar x])

/-! ### One commit -/

/-- An entry of a table in a state: the state, the table and the keys. -/
private structure Place where
  state : Expr
  table : String
  keys : List Expr
  deriving BEq

private def visit (hits : IO.Ref (Array Place)) (e : Expr) : MetaM Unit := e.forEach fun e => do
  unless e.getAppNumArgs == 2 do return
  unless !e.hasLooseBVars && e.getAppFn.isFVar && (← isState e.getAppFn) do return
  let (.lit (.strVal table),some (_,keys)) := (e.getArg! 0,(e.getArg! 1).listLit?) | return
  hits.modify fun xs => let x := ⟨e.getAppFn,table,keys⟩; if xs.contains x then xs else xs.push x

/-- All entries in the goal and in the facts, and those that the updates name. -/
private def places (g : MVarId) (s : Expr) (us : List Expr) : MetaM (Array Place) := g.withContext do
  let hits ← IO.mkRef (#[] : Array Place)
  let visit := visit hits
  visit (← instantiateMVars (← g.getType))
  for d in ← getLCtx do
    if d.userName.eraseMacroScopes == `h || d.userName == `same then visit (← instantiateMVars d.type)
  for u in us do
    let u ← whnf u
    let (.lit (.strVal table),keys) := (← whnf (u.getArg! 0),← listOf (u.getArg! 1)) | continue
    hits.modify fun xs => let x := ⟨s,table,keys⟩; if xs.contains x then xs else xs.push x
    -- A sum counts the entry only if a field that is its key has a value of the right type.
    keys.forM visit
  hits.get

/-- The sums over a part of the records that these places belong to. The claim is one of them, at the keys of the goal. -/
private def sharesIn (x : Commit) (g : MVarId) (all : Array Place) : MetaM (List Share) := g.withContext do
  let rules := (x.job.spec.invariants.map (·.rule) ++ x.job.claims.map (·.rule)).eraseDups.filter fun r =>
    r matches .sum .. && r.whole?.isNone
  if rules.isEmpty then return []
  let goal ← instantiateMVars (← g.getType)
  let own := if goal.isAppOfArity ``SumAt 5 then goal.appArg!.listLit?.map (·.2) else none
  let apart ← unequal g
  return rules.flatMap fun r => shares r (all.toList.map fun y => (y.table,y.keys)) apart (if r == x.claim.rule then own else none)

/-- The entries that the total and the summands read. -/
private def sharePlaces (y : Share) (s : Expr) : List Place := y.places.map fun (T,ks) => ⟨s,T,ks⟩

/-- Two keys whose equality decides whether two places are one, or two records of a sum. -/
private def undecided (g : MVarId) (xs : Array Place) (sums : List Share) : MetaM (Option (Expr × Expr)) := g.withContext do
  let apart ← unequal g
  let open_ := fun (xs ys : List Expr) =>
    if xs.length != ys.length || (xs.zip ys).any fun (a,b) => apart a b then none else (xs.zip ys).find? fun (a,b) => a != b
  for x in xs, i in [0:xs.size] do
    for y in xs[:i] do
      unless x.table == y.table do continue
      if let some r := open_ x.keys y.keys then return some r
  for y in sums do
    for (a,i) in y.inner.zipIdx do
      for b in y.inner.take i do
        if let some r := open_ a b then return some r
  return none

/-- `Rule.Holds` in a state for all rules that are known there. -/
private def Commit.rules (x : Commit) (g : MVarId) (state : Expr) : MetaM (List (Rule × Expr)) := g.withContext do
  let hit (list : Expr) (i : Nat) (e : Expr) : MetaM Expr := do
    let lhs ← mkAppM ``GetElem?.getElem? #[list,mkNatLit i]
    let rhs ← mkAppM ``Option.some #[e]
    mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq lhs rhs)
  let mut out := []
  if let some valid ← find g ``Valid state then
    let p := (← inferType valid).getArg! 0
    let list ← mkAppM ``Core.Spec.invariants #[p]
    for (i,k) in x.job.spec.invariants.zipIdx do
      out := out ++ [(i.rule,← mkAppM ``invariant_at #[valid,mkNatLit k,toExpr i,← hit list k (toExpr i)])]
  if let some claimed ← find g ``Claimed state then
    let list := (← inferType claimed).getArg! 0
    for (c,k) in x.job.claims.zipIdx do
      out := out ++ [(c.rule,← mkAppM ``claim_at #[claimed,mkNatLit k,toExpr c,← hit list k (toExpr c)])]
  return out

private def keyLists (ks : List (List Expr)) : MetaM Expr := do mkListLit nats (← ks.mapM (mkListLit nat))

/-- Closes a side condition about keys. -/
private def sure (type : Expr) : TacticM (Option Expr) := do
  let goal ← mkFreshExprSyntheticOpaqueMVar type
  let some g ← simpAll goal.mvarId! | return some (← instantiateMVars goal)
  for g in ← pieces g do unless ← linear g do return none
  return some (← instantiateMVars goal)

/-- The updates of the commit, in their present form. -/
private def updates (g : MVarId) : MetaM (Expr × List Expr) := g.withContext do
  let some change ← find g ``Changes | throwError "no commit"
  return (change,← listOf ((← inferType change).getArg! 0))

/-- Says that all updates of a table are at these places. -/
private def covers (us T xs : Expr) : MetaM Expr := do
  withLocalDeclD `u (.const ``Update []) fun u => do
    let mem ← mkAppM ``Membership.mem #[us,u]
    let same ← mkEq (← mkAppM ``Update.table #[u]) T
    mkForallFVars #[u] (← mkArrow mem (← mkArrow same (← mkAppM ``Membership.mem #[xs,← mkAppM ``Update.keys #[u]])))

private def note (x : Commit) (g : MVarId) (example? : Option Tactic.Refute.Example) (text : MessageData) : M Unit :=
  g.withContext do
  let lost := (← getLCtx).any (·.userName == `lost)
  let example? := if lost then none else example?
  let text := if lost then m!"the search left out a condition of the method\n{text}" else text
  let entry? (e : Expr) : Option (String × List Expr) := do
    guard (e.getAppNumArgs == 2 && e.getAppFn.isFVar)
    let (.lit (.strVal T),some (_,ks)) := (e.getArg! 0,(e.getArg! 1).listLit?) | none
    return (T,ks)
  -- the projections of a call have the names of the language
  let ambient := fun (e : Expr) => match e with
    | .proj ``Ctx i _ => ["caller","self","paid","balance","now"][i]?
    | _ => ([(``Ctx.sender,"caller"),(``Ctx.self,"self"),(``Ctx.value,"paid"),(``Ctx.balance,"balance"),
        (``Ctx.time,"now")].find? (e.isAppOf ·.1)).map (·.2)
  let show_ (e : Expr) : MetaM String := do
    if let some a := ambient e then return a
    return toString (← ppExpr e)
  let add (o : Open) : M Unit := modify fun f => {f with opens := f.opens.push o}
  let some e := example? | add ⟨x.job.entry,x.claim.line,x.line,none,← text.toString⟩
  let mut values := []
  let mut before := []
  let mut after := []
  for (a,n) in e.values do
    if let some (T,ks) := entry? a then
      let ks ← ks.mapM (show_ · : Expr → M String)
      let name := T ++ if ks.isEmpty then "" else s!"[{String.intercalate ", " ks}]"
      if x.s != x.t && a.getAppFn == x.t then after := after ++ [(name,n)] else before := before ++ [(name,n)]
    -- only the caller matters if nothing mentions the rest
    else unless n == 0 && (ambient a).any (· != "caller") do values := values ++ [(← show_ a,n)]
  -- An argument that equals something else has lost its name. The answers of other contracts have such a list too.
  for d in ← getLCtx do
    if d.isImplementationDetail || !d.type.isAppOf ``Given then continue
    let #[names,args] := (← instantiateMVars d.type).getAppArgs | throwError "Given"
    for name in (names.listLit?.map (·.2)).getD [], arg in ← listOf args do
      let .lit (.strVal name) := name | continue
      if name.isEmpty || (values.lookup name).isSome || (← show_ arg) == name then continue
      let arg := arg.replace fun a =>
        (e.values.find? fun (b,_) => b == a || (ambient a).isSome && ambient a == ambient b).map (mkNatLit ·.2)
      if let some n := Tactic.Refute.value? arg then values := values ++ [(name,n)]
  let changes := (before.map (·.1) ++ after.map (·.1)).eraseDups.map fun name =>
    (name,before.lookup name,after.lookup name)
  add ⟨x.job.entry,x.claim.line,x.line,some (values,changes),← text.toString⟩

/-- Without the bounds of numbers that nothing else mentions. They only slow down the search.
    A bound of a sum or a product says something about its parts, so it stays. -/
private def relevant (g : MVarId) : MetaM MVarId := g.withContext do
  let mut facts := #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← isProp d.type) then facts := facts.push (d.fvarId,← instantiateMVars d.type)
  let goal ← instantiateMVars (← g.getType)
  let mut g := g
  for (h,t) in facts do
    let some x := (match t.getAppFnArgs with
      | (``LT.lt,#[_,_,x,b]) => if b.nat?.any (0 < ·) then some x else none
      | _ => none) | continue
    unless x.getAppFn.isFVar do continue
    if x.isFVar || (goal.find? (· == x)).isSome then continue
    unless facts.any (fun (h',t') => h' != h && (t'.find? (· == x)).isSome) do g ← g.tryClear h
  return g

/-- The facts for a search, if it can evaluate all of them. It would leave out the others, and numbers
    that violate a fact are no example. -/
private def facts? (g : MVarId) : MetaM (Option (Array Expr)) := g.withContext do
  let mut hyps := #[]
  if (← getLCtx).any (·.userName == `lost) then return none
  for d in ← getLCtx do
    if [`h,`same].contains d.userName.eraseMacroScopes && !d.isImplementationDetail then
      for h in ← Tactic.Refute.conjuncts (← instantiateMVars d.type) do
        try discard <| (Tactic.Refute.prop h [] 60).run {} catch _ => return none
        hyps := hyps.push h
  return some hyps

/-- Numbers that satisfy the facts and break the condition. -/
private def search (g : MVarId) (runs : Nat) : MetaM (Option Tactic.Refute.Example) := g.withContext do
  let some hyps ← facts? g | return none
  Tactic.Refute.search hyps (← instantiateMVars (← g.getType)) runs

/-- A sum with differences, as terms and how often each of them occurs. -/
private partial def summands (e : Expr) (k : Int) (out : List (Expr × Int)) : List (Expr × Int) :=
  match e.getAppFnArgs with
  | (``HAdd.hAdd,#[_,_,_,_,a,b]) => summands b k (summands a k out)
  | (``HSub.hSub,#[_,_,_,_,a,b]) => summands b (-k) (summands a k out)
  | _ => match out.lookup e with
    | some n => (out.filter (·.1 != e)) ++ [(e,n+k)]
    | none => out ++ [(e,k)]

/-- An invariant can say what an entry has become only together with other entries. Solves such
    equations for the entries after the commit that no fact defines. -/
private def solved (x : Commit) (g : MVarId) : MetaM MVarId := g.withContext do
  let isNew := fun (e : Expr) => e.getAppFn == x.t
  let mut equations := []
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some (type,a,b) := (← instantiateMVars d.type).eq? then
      if type.isConstOf ``Nat then equations := equations ++ [(a,b)]
  let mut known : List (Expr × List (Expr × Int)) := []
  for (a,b) in equations do
    let rest := summands b 1 []
    if isNew a && (known.lookup a).isNone && !rest.any (isNew ·.1) then known := known ++ [(a,rest)]
  let mut g := g
  for (a,b) in equations do
    let mut row := []
    for (e,k) in summands b (-1) (summands a 1 []) do
      for (e',k') in (known.lookup e).getD [(e,1)] do
        row := (row.filter (·.1 != e')) ++ [(e',k*k' + (row.lookup e').getD 0)]
    row := row.filter (·.2 != 0)
    let [(e,k)] := row.filter (isNew ·.1) | continue
    unless k.natAbs == 1 do continue
    let rest := (row.filter (·.1 != e)).map fun (e',n) => (e',-(k*n))
    let total (xs : List (Expr × Int)) : MetaM Expr := do
      let xs ← xs.mapM fun (e,n) => if n.natAbs == 1 then pure e else mkAppM ``HMul.hMul #[mkNatLit n.natAbs,e]
      match xs with
      | [] => return mkNatLit 0
      | y :: ys => ys.foldlM (fun a b => mkAppM ``HAdd.hAdd #[a,b]) y
    let (plus,minus) := rest.partition (·.2 > 0)
    let value ← if minus.isEmpty then total plus else mkAppM ``HSub.hSub #[← total plus,← total minus]
    let proof ← g.withContext do mkFreshExprSyntheticOpaqueMVar (← mkEq e value)
    unless ← linear proof.mvarId! do continue
    known := known ++ [(e,rest)]
    g ← put g proof `h
  return g

/-- The unknowns of a linear condition, with products of literals only. `none` if it is not one. -/
private partial def unknowns (e : Expr) (out : List Expr := []) : Option (List Expr) :=
  match e.getAppFnArgs with
  | (``HAdd.hAdd,#[_,_,_,_,a,b]) | (``HSub.hSub,#[_,_,_,_,a,b]) => do unknowns b (← unknowns a out)
  | (``HMul.hMul,#[_,_,_,_,a,b]) => do
    guard (a.nat?.isSome || b.nat?.isSome)
    unknowns b (← unknowns a out)
  | (``HDiv.hDiv,#[_,_,_,_,a,b]) => do guard b.nat?.isSome; unknowns a out
  | (``LE.le,#[_,_,a,b]) | (``LT.lt,#[_,_,a,b]) => do unknowns b (← unknowns a out)
  | (``Eq,#[t,a,b]) => do guard (t.isConstOf ``Nat); unknowns b (← unknowns a out)
  | (``Not,#[a]) => unknowns a out
  | (n,_) =>
    if e.nat?.isSome then some out
    else if [``HMod.hMod,``HPow.hPow,``ite,``Or,``And].contains n || e.isForall then none
    else some (if out.contains e then out else e :: out)

/-- Linear arithmetic from the facts that the goal depends on. `linear` takes all facts and therefore
    splits no cases, but a difference of natural numbers is two. -/
private def direct (g : MVarId) : MetaM Bool := g.withContext do
  let some start := unknowns (← instantiateMVars (← g.getType)) | return false
  let mut seen := start
  let mut left := #[]
  let mut used := []
  for d in ← getLCtx do
    if d.userName.eraseMacroScopes == `h && !d.isImplementationDetail then
      if let some us := unknowns (← instantiateMVars d.type) then left := left.push (d.toExpr,us)
  repeat
    let (near,far) := left.partition fun (_,us) => us.any seen.contains
    if near.isEmpty then break
    for (h,us) in near do
      used := h :: used
      for u in us do unless seen.contains u do seen := u :: seen
    left := far
  let old ← saveState
  let done ← try Tactic.limited 100000 do
      let some g ← g.falseOrByContra | return
      g.withContext do
        let negated := (← getLCtx).lastDecl.toList.map (·.toExpr)
        Omega.omega (← Tactic.unchained (negated ++ used)) g {}
    catch _ => pure none
  if done.isNone then old.restore
  return done.isSome

/-- The arithmetic that is left. -/
private def close (x : Commit) (g : MVarId) : M Unit := do
  let some g ← simpAll g | return
  let g ← solved x (← relevant g)
  for g in ← pieces g do
    if ← linear g then continue
    if ← direct g then continue
    match ← search g 400 with
    | some e => note x g e "false"
    | none => modify fun f => {f with later := f.later.push (x,g)}

/-- That these keys belong to objects of the types. -/
private def ofObjects (xs : Expr) (tys : List Ty) : MetaM Expr :=
  withLocalDeclD `k nats fun k => do
    mkForallFVars #[k] (← mkArrow (← mkAppM ``Membership.mem #[xs,k]) (← mkAppM ``keysFit #[toExpr tys,k]))

/-- Introduces keys of these types, and that they are objects. -/
private def introKeys (g : MVarId) (tys : List Ty) : MetaM MVarId := do
  let mut g := g
  for _ in tys do
    let [g'] ← g.applyConst ``every_cons | throwError "every"
    g := (← (← g'.intro `key).2.intro `raw).2
  let [g'] ← g.applyConst ``every_nil | throwError "every"
  return g'

/-- Every summand outside of the places `xs` is what it was. -/
private def shareStill (y : Share) (x : Commit) (g : MVarId) (change xs : Expr) : TacticM (Option Expr) := g.withContext do
  let goal ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Spec.Expr.Still #[toExpr y.part,toExpr y.tys,x.s,x.t,← mkListLit nat y.keys,xs])
  let some type ← unfoldDefinition? (← goal.mvarId!.getType) | return none
  let g ← introKeys (← goal.mvarId!.replaceTargetDefEq type) y.tys
  let (_,g) ← g.intro `raw
  let some g ← learn g | return some (← instantiateMVars goal)
  let some g ← simpAll g | return some (← instantiateMVars goal)
  let hits ← IO.mkRef #[]
  g.withContext do visit hits (← instantiateMVars (← g.getType))
  let same ← keyFacts g
  let eqs ← g.withContext do (← hits.get).filterMapM fun p => do
    unless p.state == x.t do return none
    let one ← mkAppM ``change_at #[change,toExpr p.table,← mkListLit nat p.keys]
    let (r,proof) ← simpTerm (← inferType one) true more same
    if r.eq?.isSome then some <$> mkEqMP proof one else return none
  let some g ← simpGoal g true more (same ++ eqs) | return some (← instantiateMVars goal)
  for g in ← pieces g do unless ← linear g do return none
  return some (← instantiateMVars goal)

/-- What the rule says before the commit. A constructor begins with records that nobody has written to. -/
private def shareBefore (y : Share) (x : Commit) (g : MVarId) (olds : List (Rule × Expr)) : TacticM (Option Expr) := g.withContext do
  let keys ← mkListLit nat y.keys
  if let some old := olds.lookup y.rule then
    let some fit ← sure (← mkAppM ``keysFit #[toExpr y.outer,keys]) | return none
    return some (← mkAppM ``sum_at #[old,keys,fit])
  unless x.s.isConstOf ``State.empty do return none
  let zero ← mkFreshExprSyntheticOpaqueMVar (← withLocalDeclD `ks nats fun ks => do
    let each ← withLocalDeclD `k nats fun k => do
      let value ← mkAppM ``Spec.Expr.eval #[x.s,.const ``nobody [],← mkAppM ``HAppend.hAppend #[ks,k],toExpr y.part]
      mkForallFVars #[k] (← mkArrow (← mkAppM ``keysFit #[toExpr y.tys,k]) (← mkEq value (← mkAppM ``Option.some #[mkNatLit 0])))
    mkForallFVars #[ks] (← mkArrow (← mkAppM ``keysFit #[toExpr y.outer,ks]) each))
  if (← simpAll (← introKeys (← introKeys zero.mvarId! y.outer) y.tys)).isSome then return none
  let some fit ← sure (← mkAppM ``keysFit #[toExpr y.outer,keys]) | return none
  return some (← mkAppM ``sum_at #[← mkAppM ``sum_blank #[← instantiateMVars zero],keys,fit])

/-- That the total is zero at such a key. -/
private def shareVoid (y : Share) (x : Commit) (g : MVarId) (sum : Expr) (i n : Nat) : TacticM (Option Expr) := g.withContext do
  let some key := y.keys[i]? | return none
  if key.nat?.any (· != n) then return none
  let state := (← inferType sum).getArg! 3
  withLocalDeclD `same (← mkEq key (mkNatLit n)) fun same => do
    let type ← withLocalDeclD `k nats fun k => do
      let value ← mkAppM ``Spec.Expr.eval #[state,.const ``nobody [],← mkAppM ``HAppend.hAppend #[← mkListLit nat y.keys,k],toExpr y.part]
      mkForallFVars #[k] (← mkArrow (← mkAppM ``keysFit #[toExpr y.tys,k]) (← mkEq value (← mkAppM ``Option.some #[mkNatLit 0])))
    let goal ← mkFreshExprSyntheticOpaqueMVar type
    let some g ← simpAll (← introKeys goal.mvarId! y.tys) | mkVoid same goal
    for g in ← pieces g do unless ← linear g do return none
    mkVoid same goal
where
  mkVoid (same goal : Expr) : MetaM (Option Expr) := do
    return some (← mkLambdaFVars #[same] (← mkAppM ``part_zero #[sum,← instantiateMVars goal]))

/-- The places of a sum as a list, and that they are different objects. -/
private def shareList (y : Share) (g : MVarId) : TacticM (Option (Expr × Expr × Expr)) := g.withContext do
  let xs ← keyLists y.inner
  let some nd ← sure (← mkAppM ``List.Nodup #[xs]) | return none
  let some real ← sure (← ofObjects xs y.tys) | return none
  return some (xs,nd,real)

/-- What a sum over a part of the records says about the places that a commit can have changed. -/
private def shareFacts (y : Share) (x : Commit) (g : MVarId) (change : Expr) (olds news : List (Rule × Expr)) :
    TacticM (List Expr) := g.withContext do
  let some (xs,nd,real) ← shareList y g | return []
  let old ← shareBefore y x g olds
  let new ← if x.s == x.t then pure none else news.lookup y.rule |>.bindM fun h => do
    let keys ← mkListLit nat y.keys
    let some fit ← sure (← mkAppM ``keysFit #[toExpr y.outer,keys]) | return none
    return some (← mkAppM ``sum_at #[h,keys,fit])
  let changed ← match old, new with
    | some old, some new =>
      let some still ← shareStill y x g change xs | return [← mkAppM ``part_at #[new,xs,nd,real]]
      mkAppM ``part_moves #[old,new,xs,nd,real,still]
    | some h, none | none, some h => mkAppM ``part_at #[h,xs,nd,real]
    | none, none => return []
  let voids ← match old.orElse fun _ => new with
    | some h => y.voids.filterMapM fun (i,n) => shareVoid y x g h i n
    | none => pure []
  return changed :: voids

/-- Proves a condition that was set aside. -/
private def settled (x : Commit) (g : MVarId) : M Unit := do
  match ← Core.Tactic.attempt g with
  | .proved => pure ()
  | .refuted e text =>
    if (← facts? g).isSome then note x g e text
    else note x g none m!"the search cannot evaluate a condition of the method\n{← ppGoal g}"
  -- A search among more values than the prover has time for. An open claim should have an example.
  | .stuck text => note x g (← search g 10000) text

mutual

/-- A sum over a table moves with the entries that changed. -/
private partial def total (x : Commit) (all done : Array Place) (rounds : Nat) (g : MVarId) : M Unit := do
  let some (T,tys,e) := x.claim.rule.whole? | throwError "not a sum over a table"
  let (change,us) ← updates g
  let ks := (all.toList.filter (·.table == T)).map (·.keys) |>.eraseDups
  let g' ← g.withContext do
    let xs ← keyLists ks
    let some nd ← sure (← mkAppM ``List.Nodup #[xs]) | throwError "equal keys"
    let some cover ← sure (← covers (← mkListLit (.const ``Update []) us) (toExpr T) xs) | throwError "an entry is missing"
    let some real ← sure (← ofObjects xs tys) | throwError "a key without its type"
    let last (old : Expr) : MetaM (Expr × MVarId) := do
      let part ← mkAppOptM ``sum_kept #[none,none,toExpr e,none,none,none,none,old,change,xs,nd,real,cover]
      let next ← mkFreshExprSyntheticOpaqueMVar (← inferType part).bindingDomain!
      return (.app part next,next.mvarId!)
    let goal ← g.getType
    -- another total of the same table is as good, if both are equal
    let olds := (← x.rules g x.s).filter fun (r,_) => r.whole?.any fun (T',tys',_) => T' == T && tys' == tys
    match (olds.lookup x.claim.rule).orElse fun _ => olds.head?.map (·.2) with
    | some old =>
      let part ← mkAppOptM ``sum_old #[none,none,none,none,goal,old]
      let next ← mkFreshExprSyntheticOpaqueMVar (← inferType part).bindingDomain!
      g.assign (.app part next)
      let (hs,h) ← next.mvarId!.introN 3 [`n,`raw,`total]
      h.withContext do
        let (proof,rest) ← last (.fvar hs[2]!)
        h.assign proof
        return rest
    | none =>
      let (proof,rest) ← last (← mkAppM ``Total.empty #[toExpr T,toExpr tys])
      g.assign proof
      return rest
  let (_,g) ← g'.intro `raw
  let some g ← learn g | return
  let some g ← simpAll g | return
  gather x done rounds g

/-- The same for a sum over a part of the records, at the outer keys of the goal. -/
private partial def portion (x : Commit) (sums : List Share) (done : Array Place) (rounds : Nat) (g : MVarId) : M Unit := do
  let (change,_) ← updates g
  let some (_,ks) := (← instantiateMVars (← g.getType)).appArg!.listLit? | throwError "outer keys"
  let some y := sums.find? fun y => y.rule == x.claim.rule && y.keys == ks | throwError "no sum"
  let some (xs,nd,real) ← shareList y g | throwError "equal keys, or a key without its type"
  let some still ← shareStill y x g change xs | throwError "the method changes the summand of every record, or one that the search does not see"
  let some old ← shareBefore y x g (← x.rules g x.s) | throwError "the sum at entry is unknown"
  let next ← g.withContext do
    let part ← mkAppOptM ``part_kept #[none,none,none,toExpr y.total,none,none,none,old,xs,nd,real,still]
    let next ← mkFreshExprSyntheticOpaqueMVar (← inferType part).bindingDomain!
    g.assign (.app part next)
    return next.mvarId!
  let (_,g) ← next.introN 5 [`n,`x,`raw,`raw,`raw]
  let some g ← learn g | return
  let some g ← simpAll g | return
  gather x done rounds g

/-- A counter moves with the entries that it counts. By now equal keys are equal terms. -/
private partial def moved (x : Commit) (y : Tally) (done : Array Place) (rounds : Nat) (g : MVarId) : M Unit := do
  let (change,us) ← updates g
  let g ← g.withContext do
    let ks ← us.filterMapM fun u => do
      let u ← whnf u
      let .lit (.strVal T) ← whnf (u.getArg! 0) | throwError "an update without a table"
      if T == y.table then some <$> listOf (u.getArg! 1) else return none
    let xs ← keyLists ks.eraseDups
    let some nd ← sure (← mkAppM ``List.Nodup #[xs]) | throwError "equal keys"
    let some cover ← sure (← covers (← mkListLit (.const ``Update []) us) (toExpr y.table) xs) | throwError "an entry is missing"
    let typed ← ofObjects xs y.keys
    let some typed ← sure typed | throwError "a key without its type"
    let goal := (← instantiateMVars (← g.getType)).headBeta
    let part ← mkAppOptM ``Tally.Moves.of #[x.s,x.t,goal.appArg!,toExpr y.counter,toExpr y.table,toExpr y.fields,toExpr y.keys,
      toExpr y.owner,toExpr y.step,none,change,xs,nd,cover,typed]
    let next ← mkFreshExprSyntheticOpaqueMVar (← inferType part).bindingDomain!
    g.assign (← mkExpectedTypeHint (.app part next) goal)
    return next.mvarId!
  let some g ← simpAll g | return
  gather x done rounds g

/-- Collects what is known about every entry that matters, until nothing new appears. -/
private partial def gather (x : Commit) (done : Array Place) (rounds : Nat) (g : MVarId) : M Unit := do
  let some g ← learn g | return
  if ← dead? g then return
  let (_,us) ← updates g
  let all ← places g x.s us
  let sums ← sharesIn x g all
  let all := (sums.flatMap (sharePlaces · x.s)).foldl (fun xs y => if xs.contains y then xs else xs.push y) all
  if let some (a,b) ← undecided g all sums then
    let (yes,no) ← g.byCases (← g.withContext <| mkEq a b) `h
    if ← dead? no.mvarId then pure () else gather x #[] rounds no.mvarId
    unless ← dead? yes.mvarId do
      let g ← join (← yes.mvarId.rename yes.fvarId `same) yes.fvarId
      gather x #[] rounds g
    return
  let fresh := all.filter fun y => !done.contains y
  if fresh.isEmpty || rounds = 0 then
    let goal ← g.withContext do instantiateMVars (← g.getType)
    if goal.isAppOf ``Rule.Holds then return ← total x all done rounds g
    if goal.isAppOf ``SumAt then return ← portion x sums done rounds g
    if let (some y,true) := (x.job.tally?,goal.isAppOf ``Tally.Moves) then return ← moved x y done rounds g
    return ← close x g
  let mut g := g
  let (change,us) ← updates g
  let some cover ← find g ``Covered | throwError "no commit"
  -- how the entries changed
  let at_ := (fresh.map fun y => (y.table,y.keys)).foldl (fun xs y => if xs.contains y then xs else xs.push y) #[]
  for (T,ks) in at_ do
    let args := #[toExpr T,← mkListLit nat ks]
    g ← put g (← g.withContext <| mkAppM ``change_at (#[change] ++ args))
    g ← put g (← g.withContext <| mkAppM ``cover_at (#[cover] ++ args))
  -- their types, and the rules about every key
  for state in [x.s,x.t].eraseDups do
    let some valid ← find g ``Valid state | continue
    for (T,ks) in at_ do
      let some i := x.job.spec.tables.findIdx? (·.name == T) | continue
      let some table := x.job.spec.tables[i]? | continue
      if table.value.bound.isNone then continue
      g ← put g (← g.withContext do
        let list ← mkAppM ``Core.Spec.tables #[(← inferType valid).getArg! 0]
        let rhs ← mkAppM ``Option.some #[toExpr table]
        let hit ← mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq (← mkAppM ``GetElem?.getElem? #[list,mkNatLit i]) rhs)
        mkAppM ``type_at #[valid,mkNatLit i,toExpr table,hit,← mkListLit nat ks])
    let mut seen := []
    for (T,ks) in at_ do
      let types := ((x.job.spec.tables.find? (·.name == T)).map (·.keys)).getD []
      for (r,proof) in ← x.rules g state do
        let .every tys _ := r | continue
        unless tys == types && !seen.contains (r,ks) do continue
        seen := (r,ks) :: seen
        g ← put g (← g.withContext do
          let list ← mkListLit nat ks
          let fits ← mkAppM ``keysFit #[toExpr tys,list]
          if let some fit ← sure fits then return ← mkAppM ``every_at #[proof,list,fit]
          -- What a method has just written to a field can be a key. Its bound is still `raw`, so it stays as a condition.
          withLocalDeclD `fit fits fun fit => do mkLambdaFVars #[fit] (← mkAppM ``every_at #[proof,list,fit]))
  -- sums over tables
  if done.isEmpty then
    let some g' ← learn g | return
    g := g'
    let (change,us) ← updates g
    let olds ← x.rules g x.s
    -- This can replace a variable in a key, as an address by the field that has it now. Then the entries are read again.
    let tables := (olds ++ (← x.rules g x.t)).flatMap fun (r,_) => match r with
      | .sum _ _ part _ => (Verify.readings part).map (·.1)
      | _ => []
    let known := (← g.getDecl).lctx
    let gone := fun (ks : List Expr) => ks.any (·.hasAnyFVar fun v => !known.contains v)
    if (all.any fun y => tables.contains y.table && gone y.keys) || sums.any fun y => (y.keys :: y.inner).any gone then
      return ← gather x #[] (rounds-1) g
    -- a sum with few objects is the sum of all their entries
    for (r,old) in olds do
      let some (_,tys,_) := r.whole? | continue
      let all := few tys
      if all.isEmpty then continue
      let fact ← g.withContext do
        let xs ← keyLists (all.map (·.map toExpr))
        let some nd ← sure (← mkAppM ``List.Nodup #[xs]) | return none
        let some real ← sure (← ofObjects xs tys) | return none
        some <$> mkAppM ``sum_whole #[old,xs,nd,real,← mkEqRefl (toExpr (some all.length))]
      if let some fact := fact then g ← put g fact
    for (r,new) in ← x.rules g x.t do
      let some (T,tys,_) := r.whole? | continue
      let ks := (all.toList.filter (·.table == T)).map (·.keys) |>.eraseDups
      let fact ← g.withContext do
        let xs ← keyLists ks
        let some nd ← sure (← mkAppM ``List.Nodup #[xs]) | return none
        let some cover ← sure (← covers (← mkListLit (.const ``Update []) us) (toExpr T) xs) | return none
        let some real ← sure (← ofObjects xs tys) | return none
        match olds.lookup r with
        | some old => some <$> mkAppM ``sum_moves #[old,new,change,xs,nd,real,cover]
        | none => some <$> mkAppM ``sum_starts #[new,change,xs,nd,real,cover]
      if let some fact := fact then g ← put g fact
    for y in sums do
      for fact in ← shareFacts y x g change olds (← x.rules g x.t) do g ← put g fact
  gather x (done ++ fresh) (rounds-1) g

end

/-- One claim after one commit. -/
private def condition (x : Commit) (g : MVarId) : M Unit := do
  let mut g := g
  -- the claim itself
  match x.claim.rule with
  | .every tys test =>
    g ← g.replaceTargetDefEq (← g.withContext do withLocalDeclD `ks nats fun ks => do
      mkForallFVars #[ks] (← mkArrow (← mkAppM ``keysFit #[toExpr tys,ks])
        (← mkAppM ``Expr.True #[x.t,.const ``nobody [],ks,toExpr test])))
    g ← introKeys g tys
  | r => match r, r.whole? with
    | .grows .., _ => pure ()
    | .sum outer tys part total, none =>
      g ← g.replaceTargetDefEq (← g.withContext do withLocalDeclD `ks nats fun ks => do
        mkForallFVars #[ks] (← mkArrow (← mkAppM ``keysFit #[toExpr outer,ks])
          (← mkAppM ``SumAt #[toExpr tys,toExpr part,toExpr total,x.t,ks])))
      g ← introKeys g outer
    | _, _ => g ← g.replaceTargetDefEq (← g.withContext <| mkAppM ``Rule.Holds #[x.t,toExpr r])
  -- the rules about single numbers
  for state in [x.s,x.t].eraseDups do
    for (r,proof) in ← x.rules g state do
      if r matches .holds _ then g ← put g proof
  -- the rules about the change
  let known (name : Name) : MetaM Expr := g.withContext do
    let some d := (← getLCtx).findFromUserName? name | throwError "no commit"
    return d.toExpr
  -- a rule about a state at rest has no commit and does not need them
  unless x.job.first do
    for (i,k) in x.job.spec.invariants.zipIdx do
      unless i.rule matches .grows .. do continue
      g ← put g (← g.withContext do
        let list ← mkAppM ``Core.Spec.invariants #[(← inferType (← find g ``Valid x.t).get!).getArg! 0]
        let rhs ← mkAppM ``Option.some #[toExpr i]
        let hit ← mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq (← mkAppM ``GetElem?.getElem? #[list,mkNatLit k]) rhs)
        mkAppM ``keeps_at #[← known `keeps,← mkEqRefl (.const ``Bool.false []),mkNatLit k,toExpr i,hit])
  -- the least and the greatest values
  let (change,us) ← updates g
  for (u,i) in us.zipIdx do
    let (.lit (.strVal T),``Delta.solve,#[k]) := (← whnf (u.getArg! 0),(← whnf (u.getArg! 2)).getAppFnArgs) | continue
    if (← whnf k).isConstOf ``Choice.only then continue
    let some table := x.job.spec.tables.find? (·.name == T) | continue
    let rs := (x.job.spec.invariants.map (·.rule)).filter fun r => r.reads T || r.sums? T
    -- Such rules say something about other entries too, so the neighbour cannot be tested here.
    if rs.any (· matches .sum .. | .every ..) then g ← put g (.const ``trivial []) `lost; continue
    let next ← g.withContext do
      let some valid ← find g ``Valid x.t | throwError "no commit"
      let list := (← inferType change).getArg! 0
      let one ← mkAppM ``Option.some #[mkApp3 (.const ``Update.mk []) (toExpr T) (u.getArg! 1) (mkApp (.const ``Delta.solve []) k)]
      let here ← mkAppM ``List.mem_of_getElem? #[← mkExpectedTypeHint (← mkEqRefl one)
        (← mkEq (← mkAppM ``GetElem?.getElem? #[list,mkNatLit i]) one)]
      let part ← mkAppM ``firm_next #[← known `firm,change,valid,← known `keeps,toExpr T,u.getArg! 1,k,here,toExpr rs]
      let all ← mkExpectedTypeHint (← mkEqRefl (toExpr rs)) (← inferType part).bindingDomain!
      let types ← mkExpectedTypeHint (← mkEqRefl (.const ``Bool.true []))
        ((← inferType (mkAppN part #[all,toExpr table.value])).bindingDomain!)
      let proof := mkAppN part #[all,toExpr table.value,types]
      mkExpectedTypeHint proof (← whnfR (← inferType proof))
    g ← put g next
  unless x.claim.rule matches .sum .. do
    let some g' ← simpAll g | return
    g := g'
  gather x #[] 4 g

/-- A tally after one commit, for any key of the counter. -/
private def counted (y : Tally) (x : Commit) (g : MVarId) : M Unit := do
  let mut g ← g.replaceTargetDefEq (← g.withContext do withLocalDeclD `ks nats fun ks => do
    mkForallFVars #[ks] (← mkArrow (← mkAppM ``keysFit #[toExpr y.fields,ks]) (← mkAppM ``Tally.Moves #[toExpr y,x.s,x.t,ks])))
  g ← introKeys g y.fields
  for state in [x.s,x.t] do
    for (r,proof) in ← x.rules g state do
      if r matches .holds _ then g ← put g proof
  gather x #[] 4 g

/-- A claim that the search cannot follow stays open like one that it cannot prove. -/
private def attempt (x : Commit) (g : MVarId) (run := condition) : M Unit := do
  let old ← Tactic.saveState
  try run x g catch e =>
    let text ← e.toMessageData.toString
    old.restore
    note x g none s!"the search stopped: {text}"

/-- A rule still holds if it held before and depends only on tables without an update. -/
theorem holds_untouched {us : List Update} {s t : Spec.State} {r : Rule} (ts : List String) (change : Changes us s t) (held : r.Holds s)
    (apart : (r.within ts && ts.all fun T => us.all (·.table != T)) = true) : r.Holds t := by
  simp only [Bool.and_eq_true,List.all_eq_true,bne_iff_ne] at apart
  exact Rule.holds_within (fun T m => funext fun ks =>
    (change.still (xs := []) (fun u mu e => absurd e (apart.2 T m u mu)) ks List.not_mem_nil).symm) apart.1 held

/-- Proves a claim by `holds_untouched`, without a look at any number. Most commits change one table, and most invariants are about others. -/
private def untouched (x : Commit) (k : Nat) (us : List Expr) (g : MVarId) : MetaM Bool := g.withContext do
  if x.job.first then return false
  let mut written := []
  for u in us do
    let .lit (.strVal T) ← whnf ((← whnf u).getArg! 0) | return false
    written := T :: written
  let ts := (x.job.spec.tables.map (·.name)).eraseDups.filter fun T => !written.contains T && (x.claim.rule.reads T || x.claim.rule.sums? T)
  unless x.claim.rule.within ts do return false
  let some claimed ← find g ``Claimed x.s | return false
  let some change ← find g ``Changes | return false
  let list := (← inferType claimed).getArg! 0
  let one ← mkAppM ``Option.some #[toExpr x.claim]
  let hit ← mkExpectedTypeHint (← mkEqRefl one) (← mkEq (← mkAppM ``GetElem?.getElem? #[list,mkNatLit k]) one)
  let part ← mkAppM ``holds_untouched #[toExpr ts,change,← mkAppM ``claim_at #[claimed,mkNatLit k,toExpr x.claim,hit]]
  let apart ← mkExpectedTypeHint (← mkEqRefl (.const ``Bool.true [])) (← inferType part).bindingDomain!
  g.assign (← mkExpectedTypeHint (.app part apart) (← g.getType))
  return true

/-- All claims after one commit. -/
private def settle (k : Job) (line : Nat) (g : MVarId) : M Unit := do
  let (goal,s) ← g.withContext do
    let goal ← instantiateMVars (← g.getType)
    let some s := (match goal.getArg! 4 with | .proj _ _ f => some f | e => if e.isAppOfArity ``Frame.state 1 then some e.appArg! else none)
      | return (goal,goal.getArg! 4)
    let s ← field 0 s
    let us ← mkListLit (.const ``Update []) (← listOf (goal.getArg! 5))
    return (mkAppN goal.getAppFn ((goal.getAppArgs.set! 4 s).set! 5 us),s)
  let g ← g.replaceTargetDefEq goal
  let (_,g) ← g.intro `some
  let (t,g) ← g.intro `after
  let (_,g) ← g.introN 5 [`cover,`change,`valid,`keeps,`firm]
  let [now,change] ← g.applyConst ``And.intro | throwError "commit"
  let mut g := now
  let (_,us) ← updates g
  for (claim,i) in k.claims.zipIdx do
    let [one,rest] ← g.applyConst ``claimed_cons | throwError "claims"
    let x : Commit := {job := k, line, claim, s, t := .fvar t}
    if claim.rule matches .grows .. then for _ in ← one.applyConst ``trivial do throwError "claims"
    else unless ← untouched x i us one do attempt x one
    g := rest
  for _ in ← g.applyConst ``claimed_nil do throwError "claims"
  g := change
  if let some y := k.tally? then
    return ← attempt {job := k, line, claim := {rule := .holds (.lit 1)}, s, t := .fvar t} g (counted y)
  if k.first then
    for _ in ← g.applyConst ``trivial do throwError "claims"
    return
  for claim in k.claims do
    if claim.except.contains k.entry then
      let [free,rest] ← g.applyConst ``kept_free | throwError "claims"
      unless (← simpGoal free true []).isNone do throwError "except"
      g := rest
    else
      let [one,rest] ← g.applyConst ``kept_cons | throwError "claims"
      if claim.rule matches .grows .. then attempt {job := k, line, claim, s, t := .fvar t} one
      -- the other forms say nothing about a change
      else for _ in ← one.applyConst ``trivial do throwError "claims"
      g := rest
  for _ in ← g.applyConst ``kept_nil do throwError "claims"

/-! ### Following a flow -/

private partial def walk (k : Job) (line : Nat) (names : List String) (g : MVarId) : M Unit := do
  let some g ← learn g | return
  trace[Hence.core.goal] "{g}"
  if ← dead? g then return
  g.withContext do
  let goal ← instantiateMVars (← g.getType)
  let flow := goal.appArg!.headBeta
  let (head,args) := flow.getAppFnArgs
  let go := walk k
  -- The lists of a frame are written out before a rule reads them.
  let at' (i : Nat) (body : Option (Nat × Expr) := none) : M (MVarId × Expr) := do
    let mut args := args.set! i (← frame args[i]!)
    if let some (j,b) := body then args := args.set! j b
    let flow := mkAppN flow.getAppFn args
    let head := goal.getAppFn
    let all := goal.getAppArgs.set! 3 (← field 0 args[i]!)
    return (← g.replaceTargetDefEq (mkAppN head (all.set! 4 flow)),flow)
  match head with
  | ``Body.run =>
    let body ← whnf args[3]!
    let (g,_) ← at' 4 (3,body)
    match body.getAppFnArgs with
    | (``Body.stop,_) => for g in ← rule g ``safe_stop do go line [] g
    | (``Body.ret,_) => for g in ← rule g ``safe_ret do go line [] (← intros g [])
    | (``Body.step,#[n,xs,_,_]) =>
      let line ← evalNat' n
      let xs ← strings xs
      for g in ← rule g ``safe_step do go line xs g
    | (``Body.branch,#[n,_,_,_,_]) =>
      let line ← evalNat' n
      for g in ← rule g ``safe_branch do go line [] (← intros g [])
    | (``Body.inline,#[n,_,_,_,_,_]) =>
      let line ← evalNat' n
      for g in ← rule g ``safe_inline do go line [] (← intros g [])
    | _ => throwError "unknown block{indentExpr body}"
  | ``Step.run =>
    let step ← whnf args[5]!
    let (g,_) ← at' 3 (5,step)
    match step.getAppFnArgs with
    | (``Step.bind,_) => one g ``safe_bind
    | (``Step.choose,_) =>
      for g in ← rule g ``safe_choose do
        let (_,g) ← g.intro (names.head?.elim `n (.mkSimple ·))
        let (h,g) ← g.intro `picks
        let g ← put g (← g.withContext <| mkAppM ``picks_next #[.fvar h])
        go line [] g
    | (``Step.require,_) => one g ``safe_require
    | (``Step.write,_) => one g ``safe_write
    | (``Step.emit,#[event,_]) =>
      let .lit (.strVal event) ← whnf event | throwError "an event without a name"
      let some d := k.spec.events.find? (·.name == event) | throwError "an unknown event"
      let [e,found,g] ← rule g ``safe_emit | throwError "safe_emit"
      e.assign (toExpr d)
      found.assign (← mkExpectedTypeHint (← mkEqRefl (← mkAppM ``Option.some #[toExpr d])) (← instantiateMVars (← found.getType)))
      go line [] (← intros g names)
    | (``Step.send,#[_,_,_,during,_]) =>
      if (← whnf during).isAppOf ``List.nil then one g ``safe_send
      else windowed g ``safe_send_window fun g => do go line [] (← intros g [])
    | (``Step.create,_) => one g ``safe_create
    | (``Step.call,#[_,_,_,_,_,during,_]) =>
      if (← whnf during).isAppOf ``List.nil then
        for g in ← rule g ``safe_call do answered g 3 names
      else
        windowed g ``safe_window fun g => answered g 2 names
    | _ => throwError "unknown step{indentExpr step}"
  | ``finish =>
    let (g,_) ← at' 4
    for g in ← rule g ``safe_finish do
      let t ← g.withContext do instantiateMVars (← g.getType)
      if t.isForall then
        let (_,g) ← g.intro `raw
        let some g ← learn g | return
        settle k line g
      else calm g
  | _ =>
    if flow != goal.appArg! then go line names (← g.replaceTargetDefEq (.app goal.appFn! flow))
    else throwError "unknown flow{indentExpr flow}"
where
  evalNat' (e : Expr) : MetaM Nat := do
    let some n := (← instantiateMVars e).nat? <|> (← whnf e).rawNatLit? | throwError "not a number{indentExpr e}"
    return n
  strings (e : Expr) : MetaM (List String) := do
    (← listOf e).filterMapM fun x => do
      let .lit (.strVal s) ← whnf x | return none
      return some s
  one (g : MVarId) (r : Name) : M Unit := do
    for g in ← rule g r do walk k line [] (← intros g names)
  /-- The state before the commit is valid, and a commit without updates changes nothing. -/
  calm (g : MVarId) : M Unit := g.withContext do
    let t ← instantiateMVars (← g.getType)
    if t.isAppOf ``Still then
      for _ in ← g.applyConst (if k.tally?.isSome then ``Tally.still else if k.first then ``still_true else ``still_kept) do
        throwError "still"
    else if k.first then
      for g in ← g.applyConst ``Or.inl do g.refl
    else
      for g in ← g.applyConst ``Or.inr do
        for g in ← g.applyConst ``And.intro do g.assumption
  /-- A step that leaves methods open: the changes above it hold, and `next` goes on below it. -/
  windowed (g : MVarId) (r : Name) (next : MVarId → M Unit) : M Unit := do
    for g in ← rule g r do
      let t ← g.withContext do instantiateMVars (← g.getType)
      if t.isAppOf ``Commits then settle k line g
      else if t.isAppOf ``Still || t.isAppOf ``Good then calm g
      else if t.isForall then next g
      else unless (← simpGoal g true []).isNone do throwError "the window is empty"
  /-- An answer: `n` values come before the results. -/
  answered (g : MVarId) (n : Nat) (names : List String) : M Unit := do
    let mut g := g
    for _ in [0:n] do g := (← g.intro1P).2
    let (rs,g') ← g.intro `results
    g := g'
    -- everything up to `accepts sig.outputs rs`
    repeat
      let t ← g.withContext do whnfR (← instantiateMVars (← g.getType))
      let .forallE _ d .. := t | throwError "an answer without results"
      if (← g.withContext do instantiateMVars d).containsFVar rs then break
      let (_,g') ← g.intro (if ← g.withContext (isProp d) then `raw else `t)
      g := g'
    let (_,g') ← g.revert #[rs]
    let next ← intros (← spread g' names) []
    let law ← if k.laws then pure none else find next ``Trust.Obeyed
    walk k line [] (← match law with | some h => next.clear h.fvarId! | none => pure next)

/-! ### Properties -/

/-- What a file of properties proves. Bytecode does not occur in it. -/
structure Proved (source : String) (xs : List Spec.Property) : Prop where
  source : Spec.properties source = .ok xs
  holds : ∀ x ∈ xs, x.spec.Fulfils x.claims

theorem reads {source : String} {xs : List Spec.Property}
    (h : (match Spec.properties source with | .ok ys => decide (ys = xs) | .error _ => false) = true) :
    Spec.properties source = .ok xs := by
  split at h
  · next e => rw [e,of_decide_eq_true h]
  · cases h

theorem all_nil {α : Type} {q : α → Prop} : ∀ x ∈ ([] : List α), q x := by simp
theorem all_cons {α : Type} {q : α → Prop} {a : α} {xs : List α} (h : q a) (rest : ∀ x ∈ xs, q x) :
    ∀ x ∈ a :: xs, q x := by
  intro x m; rcases List.mem_cons.mp m with rfl | m
  · exact h
  · exact rest x m
theorem none_nil {α : Type} {q : α → Prop} : ∀ x ∈ (none : Option α), q x := by simp
theorem some_one {α : Type} {q : α → Prop} {a : α} (h : q a) : ∀ x ∈ some a, q x := by
  intro x m; cases m; exact h

deriving instance ToExpr for Spec.Property

def define (name : Name) (type value : Expr) : MetaM Expr := do
  withOptions (Elab.async.set · false) do
    addAndCompile (.defnDecl {name, levelParams := [], type, value, hints := .abbrev, safety := .safe})
  return .const name []

def add (name : Name) (type value : Expr) : MetaM Expr := do
  let (type,value) := (← instantiateMVars type,← instantiateMVars value)
  if type.hasMVar || value.hasMVar || value.hasSorry then throwError "the proof of {name} is not complete"
  withOptions (Elab.async.set · false) do
    Tactic.Solver.restore value
    addDecl (.thmDecl {name, levelParams := [], type, value})
  return .const name []

register_option hence.property.effort : Nat := {
  defValue := 2000000
  descr := "heartbeats, in thousands, that one method may take"
}

/-- Every method has its own budget. A limit that stops the search leaves the claims open.
    `stopped` gets the reason, because time is not the only limit. Numbers of two words have
    bounds like 2^512, which Lean evaluates only if the exponent is allowed. -/
private def budget {α} (x : TermElabM α) (stopped : String → TermElabM α) : TermElabM α := do
  let most := hence.property.effort.get (← getOptions) * 1000
  tryCatchRuntimeEx (withCurrHeartbeats <| withTheReader Core.Context (fun c => {c with maxHeartbeats := most}) <|
      withOptions (exponentiation.threshold.set · 4096) x) fun e => do
    unless e.isRuntime do throw e
    -- `simp` puts a line of its own before the reason.
    let lines := (← e.toMessageData.toString).splitOn "\n" |>.map (·.trimAscii.toString)
    let some reason := lines.find? fun l => !l.isEmpty && !l.endsWith ":" | stopped "the search hit a limit"
    stopped s!"the search hit a limit: {reason}"

/-- An entry, the constructor or a method, whose steps were followed. -/
private structure Walked where
  job : Job
  name : Name
  line : Nat
  /-- The statement about the entry, and its proof without the conditions in `found.later`. -/
  type : Expr
  proof : Expr
  found : Found

/-- Claims that stay open for a reason of the search and not of the protocol. -/
private def Job.stopped (k : Job) (line : Nat) (text : String) : Found :=
  {opens := k.claims.toArray.map fun c => ⟨k.entry,c.line,line,none,text⟩}

private def Found.refuted (f : Found) : Array Open := f.opens.filter (·.example?.isSome)

/-- Follows the steps of an entry up to its commits. -/
private def follow (name : Name) (k : Job) (m : Method) (p cs : Expr) : TermElabM Walked := do
  let m' ← define (name ++ `method) (.const ``Method []) (toExpr m)
  let type ← match k.tally?, k.first with
    | some y, first => mkAppM (if first then ``Tally.Starts else ``Tally.Safe) #[p,toExpr y,m']
    | none, true => mkAppM ``Method.Starts #[p,cs,m']
    | none, false => mkAppM ``Method.Safe #[p,cs,toExpr k.entry,m']
  let goal ← mkFreshExprSyntheticOpaqueMVar type
  let run : TacticM Found := do
    let mut g ← getMainGoal
    unless k.first do g := (← g.intro `s).2
    g := (← g.intro `c).2
    let (args,g') ← g.intro `args
    let (hs,g') ← g'.introN (if k.first then 1 else 3) [`real,`valid,`claimed]
    let g' ← put g' (← g'.withContext <| mkAppM ``real_facts #[.fvar hs[0]!])
    let (_,g') ← g'.revert #[args]
    g ← spread g' ((flat m.inputs).map (·.name))
    let (pays,g') ← g.intro `pays
    unless m.payable do
      g ← put g' (← g'.withContext do
        let no ← mkExpectedTypeHint (← mkEqRefl (.const ``Bool.false [])) (← mkEq (← mkAppM ``Method.payable #[m']) (.const ``Bool.false []))
        mkAppM ``unpaid #[.fvar pays,no])
    if m.payable then g := g'
    g ← g.clear pays
    let old ← Tactic.saveState
    let found ← try pure (← (do walk k m.line [] g : M Unit).run {}).2 catch e =>
      -- Without a fact that was set aside, the next step of the method can be unreadable.
      let text ← e.toMessageData.toString
      old.restore
      pure (k.stopped m.line s!"the search stopped: {text}")
    setGoals []
    return found
  let found ← IO.mkRef {}
  budget (stopped := fun text => found.set (k.stopped m.line text)) do
    discard <| Tactic.run goal.mvarId! do found.set (← run)
  return ⟨k,name,m.line,type,goal,← found.get⟩

/-- Proves the conditions that `follow` has set aside. -/
private def Walked.finish (w : Walked) : TermElabM (Except (Array Open) Expr) := do
  let found ← IO.mkRef {w.found with later := #[]}
  let limit? ← budget (stopped := fun text => return some text) do
    for (x,g) in w.found.later do
      -- One example is enough. Proofs that fail can take long.
      unless (← found.get).refuted.isEmpty do break
      discard <| Tactic.run g do
        found.set (← (settled x g : M Unit).run (← found.get)).2
        setGoals []
    return none
  let f ← found.get
  unless f.refuted.isEmpty do return .error f.refuted
  if let some text := limit? then return .error (w.job.stopped w.line text).opens
  if f.opens.isEmpty then return .ok (← add w.name w.type w.proof) else return .error f.opens

/-- Follows all entries of the specification `p`. The first one is the constructor. -/
private def followAll (root : Name) (x : Spec.Property) (p cs : Expr) (laws : Bool) (tally? : Option Tally := none) :
    TermElabM (Array Walked) := do
  let one (name : Name) (entry : String) (first : Bool) (m : Method) :=
    follow (root ++ name) {spec := x.spec, claims := x.claims, entry, first, laws, tally?} m p cs
  let mut ws := #[← one `constructor "constructor" true x.spec.creation]
  for (m,i) in x.spec.methods.zipIdx do ws := ws.push (← one (.mkSimple s!"method{i}") m.canonical false m)
  if let some m := x.spec.receive then ws := ws.push (← one `receive "receive()" false m)
  return ws

private def refuted (ws : Array Walked) : Array Open := ws.flatMap (·.found.refuted)

/-- The theorem about all entries together. -/
private def conclude (root : Name) (x : Spec.Property) (type : Expr) (rule : Name) (ws : Array Walked) :
    TermElabM (Except (Array Open) Expr) := do
  let mut opens := #[]
  let mut proofs := #[]
  for w in ws do
    match ← w.finish with
    | .ok e => proofs := proofs.push e
    | .error os =>
      opens := opens ++ os
      if os.any (·.example?.isSome) then return .error (opens.filter (·.example?.isSome))
  unless opens.isEmpty do return .error opens
  let goal ← mkFreshExprSyntheticOpaqueMVar type
  let [a,b,c] ← goal.mvarId!.applyConst rule | throwError "{rule}"
  a.assign (← mkExpectedTypeHint proofs[0]! (← a.getType))
  let methods := x.spec.methods.length
  let mut g := b
  for h in proofs[1:methods+1] do
    let [one,rest] ← g.applyConst ``all_cons | throwError "methods"
    one.assign (← mkExpectedTypeHint h (← one.getType))
    g := rest
  for _ in ← g.applyConst ``all_nil do throwError "methods"
  match proofs[methods+1]? with
  | none => for _ in ← c.applyConst ``none_nil do throwError "receive"
  | some h => for c in ← c.applyConst ``some_one do c.assign (← mkExpectedTypeHint h (← c.getType))
  return .ok (← add (root ++ `holds) type goal)

/-- Proves that a rule holds in every state that the specification allows. `text` names it in reports. -/
def restful (name : Name) (spec : Core.Spec) (p : Expr) (r : Rule) (line : Nat) (text : String) :
    TermElabM (Except (Array Open) Expr) := do
  let k : Job := {spec, claims := [{line,rule := r}], entry := text, first := true, laws := false}
  let type ← withLocalDeclD `s (.const ``Spec.State []) fun s => do
    mkForallFVars #[s] (← mkArrow (← mkAppM ``Valid #[p,s]) (← mkAppM ``Rule.Holds #[s,toExpr r]))
  let goal ← mkFreshExprSyntheticOpaqueMVar type
  let run : TacticM Found := do
    let [g] ← (← getMainGoal).applyConst ``Spec.rests | throwError "rests"
    let (s,g) ← g.intro `s
    let (_,g) ← g.introN 3 [`cover,`change,`valid]
    let found := (← (attempt {job := k, line, claim := {line,rule := r}, s := .fvar s, t := .fvar s} g : M Unit).run {}).2
    setGoals []
    return found
  let found ← IO.mkRef {}
  budget (stopped := fun why => found.set (k.stopped line why)) do
    discard <| Tactic.run goal.mvarId! do found.set (← run)
  if !(← found.get).refuted.isEmpty then return .error (← found.get).refuted
  Walked.finish ⟨k,name,line,type,goal,← found.get⟩

/-- Proves one property, if possible without the assumptions about other contracts. The flag
    tells whether they were needed. All entries are followed first. If numbers break a claim
    there, no proof is tried, because it can take long to fail. -/
def prove (root : Name) (x : Spec.Property) : TermElabM (Except (Array Open) Expr × Bool) := do
  let p ← define (root ++ `spec) (.const ``Core.Spec []) (toExpr x.spec)
  let cs ← define (root ++ `claims) (toTypeExpr (List Claim)) (toExpr x.claims)
  let assumes := !x.spec.assumes.isEmpty
  let type ← mkAppM ``Core.Spec.Fulfils #[p,cs]
  let ws ← followAll root x p cs assumes
  unless (refuted ws).isEmpty do return (.error (refuted ws),assumes)
  if assumes then
    let alone ← followAll (root ++ `alone) x p cs false
    if (refuted alone).isEmpty then
      let r ← conclude (root ++ `alone) x type ``fulfils alone
      if r.isOk then return (r,false)
  return (← conclude root x type ``fulfils ws,assumes)

/-- Does the entry `i` keep every invariant? They are claims here about the source without any of them, so none can hide a call
    that breaks another one. Each entry is a proof of its own, so entries can be proved at the same time. -/
def keeps (root : Name) (p : Core.Spec) (i : Nat) : TermElabM (Option (String × Except (Array Open) Expr)) := do
  let some (entry,first,m) := (Spec.allEntries p)[i]? | return none
  let spec := {p with invariants := []}
  let claims : List Claim := p.invariants.map fun i => {line := i.line, rule := i.rule}
  let q ← define (root ++ `spec) (.const ``Core.Spec []) (toExpr spec)
  let cs ← define (root ++ `claims) (toTypeExpr (List Claim)) (toExpr claims)
  let w ← follow (root ++ `entry) {spec, claims, entry, first, laws := !spec.assumes.isEmpty} m q cs
  return some (entry,← w.finish)

/-- Tries to prove `p.Counts x` for a definition `p` of the specification. -/
def count (root : Name) (spec : Core.Spec) (p : Expr) (x : Tally) : TermElabM (Except (Array Open) Expr) := do
  let cs ← define (root ++ `claims) (toTypeExpr (List Claim)) (toExpr ([] : List Claim))
  let y : Spec.Property := {name := x.counter, spec, claims := []}
  let ws ← followAll root y p cs false (some x)
  unless (refuted ws).isEmpty do return .error (refuted ws)
  conclude root y (← mkAppM ``Core.Spec.Counts #[p,toExpr x]) ``Spec.counts ws

def Open.json (o : Open) : Json := .mkObj [("entry",o.entry),("claim",o.claim),("line",o.line),
  ("example",match o.example? with
    | some (xs,ys) =>
      let number := fun (n : Option Nat) => match n with | some n => Json.str (toString n) | none => .null
      -- who calls always belongs to a call, also if any caller does
      let xs := if xs.any (·.1 == "caller") then xs else xs ++ [("caller",0)]
      .mkObj [("call",.arr (xs.map fun (a,n) => .arr #[a,number n]).toArray),
        ("state",.arr (ys.map fun (a,n,m) => .arr #[a,number n,number m]).toArray)]
    | none => .null),("goal",o.text)]

/-- `core_properties proved := source` proves `Proved source …` and reports each property. The
    theorem exists only if nothing stays open. -/
elab "core_properties " name:ident " := " source:ident : command => do
  let full := (← getCurrNamespace) ++ name.getId
  -- Each method has a budget of its own, so the command as a whole needs none.
  Command.liftTermElabM <| withTheReader Core.Context (fun c => {c with maxHeartbeats := 0}) do
    Tactic.Solver.required
    let src ← realizeGlobalConstNoOverloadWithInfo source
    let text ← unsafe evalExpr String (.const ``String []) (.const src [])
    let xs ← match Spec.properties text with
      | .error e => throwErrorAt source "the properties do not parse: {e}"
      | .ok xs => pure xs
    let mut proofs := #[]
    for x in xs do
      let (r,used) ← prove (full ++ .mkSimple x.name) x
      let (status,opens) := match r with | .ok _ => ("proved",#[]) | .error os => ("open",os)
      let mut trust : List (String × Json) := [("native",.null),("solvers",.null)]
      if let .ok e := r then
        proofs := proofs.push e
        let (_,native,solved) ← Tactic.Trust.shared e.getUsedConstants.toList (again := true)
        trust := Tactic.Trust.json native solved
      let row : List (String × Json) := [("name",x.name),("contract",x.spec.name),("status",status),
        ("claims",.arr (x.claims.map (·.json x.spec)).toArray),
        ("assumptions",if used then x.spec.assumesJson else .arr #[]),
        ("open",.arr (opens.map Open.json))]
      logInfoAt name m!"hence-property {(Json.mkObj (row ++ trust)).compress}"
    unless proofs.size == xs.length do throwErrorAt name "a property stays open"
    let list ← define (full ++ `properties) (toTypeExpr (List Spec.Property)) (toExpr xs)
    let goal ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Proved #[.const src [],list])
    let [a,b] ← goal.mvarId!.applyConst ``Proved.mk | throwError "Proved"
    let mut g := b
    for h in proofs do
      let [one,rest] ← g.applyConst ``all_cons | throwError "Proved"
      one.assign (← mkExpectedTypeHint h (← one.getType))
      g := rest
    for _ in ← g.applyConst ``all_nil do throwError "Proved"
    let read ← mkFreshExprSyntheticOpaqueMVar (← a.getType)
    let rest ← Tactic.run read.mvarId! do evalTactic (← `(tactic| exact reads (by native_decide)))
    unless rest.isEmpty do throwError "the source is not read as expected"
    a.assign (← instantiateMVars read)
    discard <| add full (← mkAppM ``Proved #[.const src [],list]) goal
    let (_,native,solved) ← Tactic.Trust.grounds full (again := true)
    logInfoAt name m!"hence-proved {(Json.mkObj (Tactic.Trust.json native solved)).compress}"

end Hence.Core.Prove
