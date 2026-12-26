import Hence.Core.Theory.Pools
import Hence.Core.Theory.Vaults
import Hence.Core.Theory.Step
import Lean

/-! Proofs in one line for common properties. When one does not go through, the message names the method. -/
namespace Hence.Core.Theory
open Lean Elab Tactic Meta Spec

/-- What the import with this name defines, and the answers of other contracts. -/
private def opens (root : Name) (n : Name) : Bool := n == ``Spec.Asks || root.isPrefixOf n

/-- Opens `h` with everything that the import defines, every `∧` and every `∃`, in one pass. -/
partial def openAll (root : Name) (g : MVarId) (h : FVarId) : MetaM MVarId := g.withContext do
  let mut t ← whnfR (← h.getType)
  while t.getAppFn.constName?.any (opens root) do
    let some u ← delta? t | break
    t ← whnfR u.headBeta
  if t.isAppOf ``And || t.isAppOf ``Exists then
    let g ← g.replaceLocalDeclDefEq h t
    let #[s] ← g.cases h | throwError "one case expected"
    let mut g := s.mvarId
    for f in s.fields.reverse do
      if f.isFVar && (← g.withContext do isProp (← f.fvarId!.getType)) then g ← openAll root g f.fvarId!
    return g
  let g ← g.replaceLocalDeclDefEq h t
  g.withContext do
    let some e := t.not? | return g
    let some (_,_,_) := e.eq? | return g
    -- Two tokens differ, whichever is named first.
    return (← g.note `other (← mkAppM ``Ne.symm #[.fvar h])).2

/-- The import that a specification comes from: `Pool` for `Pool.spec`. -/
def importOf (e : Lean.Expr) : TacticM Name := do
  match e.find? fun e => e.constName?.any fun n => n matches .str _ "spec" with
  | some (.const (.str root _) _) => return root
  | _ => throwError "the statement names no specification of `hence_import`"

/-- `open_step h` turns a step of an import, or `Valid`, into its equations. -/
elab "open_step " h:ident " of " root:ident : tactic => do
  let n ← realizeGlobalConstNoOverload (mkIdentFrom root (root.getId ++ `spec))
  let g ← getMainGoal
  replaceMainGoal [← openAll n.getPrefix g (← g.withContext <| getFVarId h)]

/-- Forgets how the source computes its amounts. The books of a method have to be right for any amount that it accepts. -/
elab "forget_values" : tactic => do
  let mut g ← getMainGoal
  let facts := (← g.getDecl).lctx.foldr (fun d ds => d :: ds) []
  for d in facts do
    if let some (ty,l,r) := d.type.eq? then
      if ty.isConstOf ``Nat && l.isFVar && !r.isFVar then g ← g.tryClear d.fvarId
  replaceMainGoal [g]

/-- Notes each `x ≠ y` of the hypotheses also as `y ≠ x`. `simp` takes only the direction that is written, and a source says of two
tokens only once that they differ. -/
elab "note_different" : tactic => withMainContext do
  let mut g ← getMainGoal
  let mut todo := []
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← isProp d.type) then todo := (d.toExpr,← instantiateMVars d.type) :: todo
  while true do
    let (p,t) :: rest := todo | break
    todo := rest
    if let some (l,r) := t.and? then
      todo := (.proj ``And 0 p,l) :: (.proj ``And 1 p,r) :: todo
    else if let some (_,x,y) := match t.ne? with | some e => some e | none => t.not?.bind (·.eq?) then
      if x.isRawNatLit || y.isRawNatLit || x.nat?.isSome || y.nat?.isSome then continue
      g := (← g.withContext do g.note `different (← mkAppM ``Ne.symm #[p]) (some (mkNot (← mkEq y x)))).2
  replaceMainGoal [g]

/-- With `h : x = e` puts `x` in the place of `e` everywhere else. -/
elab "rewrite_named " h:ident : tactic => withMainContext do
  let own ← getFVarId h
  let some (_,x,e) := (← instantiateMVars (← own.getType)).eq? | throwError "an equation expected"
  let mut g ← getMainGoal
  let same ← mkEqSymm (.fvar own)
  for d in ← getLCtx do
    if d.isImplementationDetail || d.fvarId == own then continue
    let t ← instantiateMVars d.type
    unless (← isProp t) && (t.find? (· == e)).isSome do continue
    let new := t.replace fun s => if s == e then some x else none
    let eq ← g.withContext do
      let P := mkLambda `y .default (← inferType x) ((← kabstract t e))
      mkCongrArg P same
    g := (← g.withContext do g.replaceLocalDecl d.fvarId new eq).mvarId
  let t ← instantiateMVars (← g.getType)
  if (t.find? (· == e)).isSome then
    g ← g.withContext do
      let P := mkLambda `y .default (← inferType x) (← kabstract t e)
      g.replaceTargetEq (t.replace fun s => if s == e then some x else none) (← mkCongrArg P same)
  replaceMainGoal [g]

/-- Gives a name to each amount that is chosen by a comparison, such as `if y < x then x - y else 0`. If the source takes it from a
transition, as in `let gross = released(x, y)`, the opened call has the calculation in every place and no name for it. -/
elab "name_choices" : tactic => do
  let mut g ← getMainGoal
  repeat
    let next ← g.withContext do
      let found ← IO.mkRef (none : Option Lean.Expr)
      let look (e : Lean.Expr) : MetaM Unit := do
        -- What has a name already stays.
        let e := match e.eq? with | some (_,.fvar _,r) => if r.isAppOfArity ``ite 5 then mkNatLit 0 else r | _ => e
        e.forEach fun e => do
          if (← found.get).isNone && e.isAppOfArity ``ite 5 && !e.hasLooseBVars && (e.getArg! 0).isConstOf ``Nat then
            if [``LT.lt,``LE.le].any (e.getArg! 1).isAppOf then found.set (some e)
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        if ← isProp d.type then look (← instantiateMVars d.type)
      look (← instantiateMVars (← g.getType))
      found.get
    let some e := next | break
    replaceMainGoal [g]
    g.withContext do
      let e ← Term.exprToSyntax e
      let x := mkIdent (← mkFreshUserName `chosen)
      evalTactic (← `(tactic| (obtain ⟨$x,choice⟩ : ∃ x, x = $e := ⟨_,rfl⟩; rewrite_named choice)))
    g ← getMainGoal
  replaceMainGoal [g]

/-- What a try has left open: whether the books are right, and what to tell the user. -/
structure Tried where
  books : Bool := true
  says : Array MessageData := #[]

initialize registerTraceClass `hence.auto

register_option hence.auto.progress : String := {
  defValue := ""
  descr := "a file to which `auto_hence` adds a line for each part that it begins, for the command `hence theorem`"
}

/-- Adds `THEOREM: PART` to the file. A run that is stopped from outside has no other way to say where it was, as Lean keeps back what
    a tactic prints until the tactic has ended. The part `done` means that the tactic has ended, with a proof or without. -/
def working (part : String) : TacticM Unit := do
  let file := hence.auto.progress.get (← getOptions)
  unless file.isEmpty do IO.FS.withFile file .append (·.putStrLn s!"{(← Term.getDeclName?).getD .anonymous}: {part}")

/-- For a tactic that proves many goals with `closes`. Each of them has the usual limit, and all together a hundred times as much. -/
def withGoals (x : TacticM α) : TacticM α := do
  let limit := Core.getMaxHeartbeats (← getOptions)
  let begun ← IO.getNumHeartbeats
  -- Afterwards the work does not count for what stands around the tactic. It could not even show an error otherwise.
  try withTheReader Core.Context (fun c => {c with maxHeartbeats := 100*limit}) x finally IO.setNumHeartbeats begun

/-- Whether the tactic proves the goal, with the limits of a theorem of its own. `set_option trace.hence.auto true` shows what stopped it. -/
def closes (g : MVarId) (t : TSyntax `tactic) : TacticM Bool := do
  let s ← saveState
  let fail (m : MessageData) : TacticM Bool := do
    let m ← addMessageContext m
    s.restore
    trace[hence.auto] m
    return false
  -- An ordinary `catch` lets the end of the limits through, and one hard goal would stop all the others.
  tryCatchRuntimeEx (do
    let limit := Core.getMaxHeartbeats (← getOptions)
    let rest ← withTheReader Core.Context (fun c => {c with maxHeartbeats := limit}) <| Core.withCurrHeartbeats <| Tactic.run g (withoutRecover (evalTactic t))
    if let some r := rest.head? then return ← fail (.ofGoal r)
    -- Some tactics go on after an error and leave a `sorry`.
    if (← instantiateMVars (.mvar g)).hasSorry then return ← fail "an error inside of a tactic"
    return true) fun e => fail e.toMessageData

/-- The fields of the state that a claim about tokens names. -/
partial def fieldsOf (e : Lean.Expr) : List Name := match e.getAppFnArgs with
  | (``List.cons,#[_,x,xs]) => (match x.eta.getAppFn.constName? with | some n => [n] | _ => []) ++ fieldsOf xs
  | _ => []

def short (n : Name) : String := n.getString!

/-- Tries the reserves `x` and `y`. With `quick` it stops at the first method whose books are wrong. -/
private def product (root x y : Name) (tokens : List Name) (quick : Bool) : TacticM Tried := do
  let id := mkIdent root
  let valid := mkIdent (root ++ `Valid)
  evalTactic (← `(tactic| refine Spec.no_arbitrage_of_product (X := $(mkIdent x)) (Y := $(mkIdent y)) (I := $valid) (fun _ _ _ h => h) (fun _ _ _ _ _ _ h _ => h) ?books ?product ?both))
  let [books,product,both] ← getGoals | throwError "three goals expected"
  let mut out : Tried := {}
  let step := mkIdent `s; let inv := mkIdent `i
  let mut missing : Array String := #[]
  unless ← closes both (← `(tactic| (intro a h; open_step h of $id; omega))) do
    missing := #[s!"{short x} == 0 || {short y} > 0",s!"{short y} == 0 || {short x} > 0"]
  -- If the invariants do not say that the tokens differ, the rest is tried as if they did. The proof counts only without that.
  let mut differ : Option Lean.Expr := none
  if let [a,b] := tokens then
    let claim ← Term.elabTermAndSynthesize (← `(∀ s, $valid s → $(mkIdent a) s ≠ $(mkIdent b) s)) none
    let g ← mkFreshExprMVar claim
    unless ← closes g.mvarId! (← `(tactic| (intro a h; open_step h of $id; omega))) do
      missing := missing.push s!"{short a} != {short b}"
      differ := some (← mkSorry claim true)
  unless missing.isEmpty do
    out := {out with says := #[m!"if it is always true, add to the contract:{String.join (missing.toList.map ("\n  invariant " ++ ·))}"]}
  let paid ← `(tactic| (open_step $step of $id; open_step $inv of $id; forget_values; subst_vars; simp [moved, Request.gain, Reply.confirms, *] <;> omega))
  let kept ← `(tactic| (open_step $step of $id; open_step $inv of $id; subst_vars; simp only [*]
                        first | exact product_kept (by grind) | exact product_kept' (by grind) | grind))
  for (g,isBooks) in [(books,true),(product,false)] do
    let hs := (if isBooks then #[`G] else #[]) ++ #[`a,`c,`name,`xs,`b,`s,`i] ++ if isBooks then #[`out,`mem] else #[]
    let (fs,g) ← g.introN hs.size hs.toList
    let some s := fs[hs.idxOf `s]? | throwError "a step expected"
    let mut goal ← g.withContext do g.replaceLocalDeclDefEq s (← whnfR (← s.getType))
    if let (some d,some a,some i) := (differ,fs[hs.idxOf `a]?,fs[hs.idxOf `i]?) then
      let (f,g') ← goal.withContext do goal.note `differ (← mkAppM' d #[.fvar a,.fvar i])
      let t ← g'.withContext do instantiateMVars (← f.getType)
      let some e := t.ne? | throwError "two tokens expected"
      let (_,g'') ← g'.withContext do g'.note `differ (← mkAppM ``Ne.symm #[.fvar f]) (some (← mkAppM ``Ne #[e.2.2.headBeta,e.2.1.headBeta]))
      let (_,g'') ← g''.withContext do g''.note `differ (.fvar f) (some (← mkAppM ``Ne #[e.2.1.headBeta,e.2.2.headBeta]))
      goal := g''
    for c in ← goal.cases s do
      let method := (c.ctorName.map short).getD "a call"
      let some f := c.fields.back? | throwError "a step expected"
      let g ← c.mvarId.rename f.fvarId! `s
      unless ← closes g (if isBooks then paid else kept) do
        out := {books := out.books && !isBooks, says := out.says.push (if isBooks
          then m!"{method}: {short x} and {short y} do not change by what it receives and pays"
          else m!"{method}: could not show that {short x} * {short y} never falls")}
        if quick && isBooks then return out
  return out

private def asked : TacticM (Name × List Name) := do
  let goal ← instantiateMVars (← getMainTarget)
  let root ← importOf goal
  match goal.getAppFnArgs with
  | (``Spec.NoArbitrage,#[_,_,ts]) => return (root,fieldsOf ts)
  | _ => throwError "no ready theorem fits this statement"

def failed (says : Array MessageData) : MessageData := MessageData.joinSep says.toList "\n"

/-- Proves `NoArbitrage` for two tokens, where `x` and `y` are the reserves by their names in the source. -/
elab "constant_product " x:ident y:ident : tactic => withMainContext do
  let (root,tokens) ← asked
  let t ← product root (root ++ `State ++ x.getId) (root ++ `State ++ y.getId) tokens false
  unless t.says.isEmpty do throwError "constant_product: not proved\n{failed t.says}"
  setGoals []

/-! ### Vaults -/

/-- Tries the fields as the books of a vault with `V` virtual shares. The answer names the methods that do not fit. With `quick`
it stops at the first one, and starts with the deposits. -/
private def vault (root assets supply shares : Name) (deposit : String) (V : Nat) (quick : Bool) : TacticM (Array MessageData) := do
  let id (n : Name) := mkIdent (root ++ `State ++ n)
  evalTactic (← `(tactic| refine Spec.no_inflation_of_shares (V := $(Lean.quote V))
    (B := fun s => ⟨$(id assets) s,$(id supply) s,$(id shares) s⟩) (by omega) ?born ?each))
  let [born,each] ← getGoals | throwError "two goals expected"
  let mut out := #[]
  let (fs,g) ← each.introN 6 [`a,`c,`m,`xs,`b,`s]
  let (some b,some s) := (fs[4]?,fs[5]?) | throwError "a step expected"
  let g ← g.withContext do g.replaceLocalDeclDefEq s (← whnfR (← s.getType))
  let money ← `(tactic| (intro G out; by_cases mem : ($(mkIdent `c)).sender ∈ G <;> simp [moved, Request.gain, Reply.confirms, Spec.ether, *] <;> omega))
  let how ← `(tactic| (dsimp only; first
    | (apply trades_nothing <;> first | with_reducible assumption | with_reducible rfl | decide | $money:tactic)
    | (apply trades_deposit <;> first | with_reducible assumption | with_reducible rfl | $money:tactic)
    | (apply trades_redeem <;> first | with_reducible assumption | with_reducible rfl | decide | $money:tactic)
    | (apply trades_gift <;> first | with_reducible assumption | with_reducible rfl | decide | $money:tactic)))
  let name (c : CasesSubgoal) := (c.ctorName.map short).getD "a call"
  let cases := (← g.cases s).toList
  for c in cases.filter (name · == deposit) ++ cases.filter (name · != deposit) do
    let some f := c.fields.back? | throwError "a step expected"
    let ways ← openStep c.mvarId f.fvarId! (c.subst.apply (.fvar b))
    unless ← ways.allM fun g => closes g how do
      out := out.push m!"{name c}: fits no deposit, redemption or gift that rounds against the caller"
      if quick then return out
  let rel := mkIdent (root ++ `create)
  unless ← closes born (← `(tactic| (rintro _ _ ⟨h⟩; simp only [$rel:ident] at h; simp [h]))) do
    out := out.push m!"the constructor: does not start with an empty vault"
  return out

/-- The numbers that the relation of a method adds to something. The virtual shares are one of them. -/
private def added (rel : Name) : MetaM (Array Nat) := do
  let some (.defnInfo d) := (← getEnv).find? rel | return #[]
  let found ← IO.mkRef #[]
  d.value.forEach fun e => do
    if let (``HAdd.hAdd,#[_,_,_,_,_,n]) := e.getAppFnArgs then
      if n.hasLooseBVars then return
      if let some n ← (Meta.evalNat n).run then
        unless (← found.get).contains n do found.modify (·.push n)
  found.get

/-- The fields of the state with so many keys, without the tokens. -/
def amounts (root : Name) (keys : Nat) (tokens : List Name) : MetaM (Array Name) := do
  let env ← getEnv
  let type := (List.replicate keys ()).foldl (fun t _ => mkForall `k .default (.const ``Nat []) t) (.const ``Nat [])
  (getStructureFields env (root ++ `State)).filterMapM fun f => do
    let some c := env.find? (root ++ `State ++ f) | return none
    let .forallE _ _ b _ := c.type | return none
    return if b == type && !tokens.contains (root ++ `State ++ f) then some f else none

def autoPool : TacticM Unit := do
  let (root,tokens) ← asked
  let fields ← amounts root 0 tokens
  let start ← saveState
  let mut near : Option (Name × Name × Array MessageData) := none
  for x in fields do
    for y in fields do
      if x == y then continue
      start.restore
      let t ← product root (root ++ `State ++ x) (root ++ `State ++ y) tokens true
      if t.says.isEmpty then setGoals []; return
      -- Where the books are right, these are the reserves, and the rest is worth telling.
      if t.books && near.all (fun (_,_,s) => t.says.size < s.size) then near := some (x,y,t.says)
  start.restore
  match near with
  | some (x,y,says) => throwError "not proved. Tried: a pool with the reserves {x} and {y}, whose product never falls\n{failed says}"
  | none => throwError "not proved. Tried: a pool of two reserves, but no two of {fields.toList} change by what the methods receive and pay"

def autoVault (root : Name) (asset : Lean.Expr) (deposit : String) (few : Nat) : TacticM Unit := do
  let token := (asset.eta.getAppFn.constName?).toList
  let numbers ← amounts root 0 token
  let tables ← amounts root 1 []
  let some rel := (← getEnv).find? (root ++ .mkSimple deposit) | throwError "{root} has no method {deposit}"
  let virtual := (← added rel.name).filter (few ≤ ·)
  if virtual.isEmpty then
    throwError "not proved. Tried: a vault with virtual shares, but {deposit} adds no number of at least {few} to the shares"
  let start ← saveState
  let mut near : Option (Name × Name × Nat × Array MessageData) := none
  for V in virtual do
    for assets in numbers do
      for supply in numbers do
        for shares in tables do
          if assets == supply then continue
          start.restore
          let says ← vault root assets supply shares deposit V true
          if says.isEmpty then setGoals []; return
          start.restore
          let says ← vault root assets supply shares deposit V false
          if near.all fun (_,_,_,s) => says.size < s.size then near := some (assets,supply,V,says)
  start.restore
  match near with
  | some (a,s,V,says) => throwError "not proved. Tried: a vault with the assets {a}, the shares {s} and {V} virtual shares\n{failed says}"
  | none => throwError "not proved. Tried: a vault with virtual shares, but there are no amounts for its assets and shares"

end Hence.Core.Theory
