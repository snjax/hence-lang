import Hence.Core.Theory.Pools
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
private def importOf (e : Lean.Expr) : TacticM Name := do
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

/-- What a try has left open: whether the books are right, and what to tell the user. -/
structure Tried where
  books : Bool := true
  says : Array MessageData := #[]

private def closes (g : MVarId) (t : TSyntax `tactic) : TacticM Bool := do
  let s ← saveState
  try
    let rest ← Tactic.run g (withoutRecover (evalTactic t))
    if rest.isEmpty then return true
    s.restore; return false
  catch _ => s.restore; return false

/-- The fields of the state that a claim about tokens names. -/
private partial def fieldsOf (e : Lean.Expr) : List Name := match e.getAppFnArgs with
  | (``List.cons,#[_,x,xs]) => (match x.eta.getAppFn.constName? with | some n => [n] | _ => []) ++ fieldsOf xs
  | _ => []

private def short (n : Name) : String := n.getString!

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
  let paid ← `(tactic| (open_step $step of $id; open_step $inv of $id; forget_values; subst_vars; simp [moved, Request.gain, *] <;> omega))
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
          else m!"{method}: may lower {short x} * {short y}")}
        if quick && isBooks then return out
  return out

private def asked : TacticM (Name × List Name) := do
  let goal ← instantiateMVars (← getMainTarget)
  let root ← importOf goal
  match goal.getAppFnArgs with
  | (``Spec.NoArbitrage,#[_,_,_,ts]) => return (root,fieldsOf ts)
  | _ => throwError "no ready theorem fits this statement"

private def failed (says : Array MessageData) : MessageData := MessageData.joinSep says.toList "\n"

/-- Proves `NoArbitrage` for two tokens, where `x` and `y` are the reserves by their names in the source. -/
elab "constant_product " x:ident y:ident : tactic => withMainContext do
  let (root,tokens) ← asked
  let t ← product root (root ++ `State ++ x.getId) (root ++ `State ++ y.getId) tokens false
  unless t.says.isEmpty do throwError "constant_product: not proved\n{failed t.says}"
  setGoals []

/-- Tries the ready theorems. When none fits, the message says what was tried and what is missing. -/
elab "auto_hence" : tactic => withMainContext do
  let (root,tokens) ← asked
  let env ← getEnv
  -- Amounts of the state that are no tokens can be the reserves.
  let fields ← (getStructureFields env (root ++ `State)).filterMapM fun f => do
    let some c := env.find? (root ++ `State ++ f) | return none
    let .forallE _ _ b _ := c.type | return none
    return if b.isConstOf ``Nat && !tokens.contains (root ++ `State ++ f) then some f else none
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

end Hence.Core.Theory
