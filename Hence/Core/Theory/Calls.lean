import Hence.Core.Theory.Tactic
import Hence.Core.Theory.Group
import Hence.Core.Theory.Sums

/-!
Any statement about a life, by induction over its calls. `Life.by_calls` takes the statement as one about the creation, the state
after it, all calls so far and the state now. The tactic `by_calls` brings a goal into this form, adds what it finds out by
itself, that some fields never change, and tries each method. It names those for which the step was not shown.
-/
namespace Hence.Core.Spec
variable {p : Core.Spec} [M : Model p]

/-- `c` as one step of the import from `a` to `b`, with the parts of the call as variables. -/
structure Turned (me : Nat) (a : M.State) (c : Call) (x : Ctx) (m : String) (xs : List (Asked M.State)) (b : M.State) : Prop where
  ctx : c.ctx = x
  method : c.method = m
  asked : c.acts.map (·.said) = xs.map (·.said)
  real : x.Real
  self : x.self = me
  before : M.Valid a
  after : M.Valid b
  step : M.Step a x m xs b

theorem Life.by_calls (h : Life p) {J : List Call → M.State → Prop}
    (starts : ∀ c s, h.creator = c → h.start = s → c.Real → c.self = h.me → M.Valid s → M.Created c [] s → J [] s)
    (each : ∀ cs a c x m xs b, Turned h.me a c x m xs b → J cs a → J (cs ++ [c]) b) :
    J h.calls h.now := by
  have go : ∀ {s t : State} {cs : List Call}, Run p h.me s cs t → Valid p s → ∀ pre,
      J pre (M.view s) → J (pre ++ cs) (M.view t) := by
    intro s t cs r
    induction r with
    | nil => intro _ pre j; simpa using j
    | @cons s t c cs fits _ ih =>
      intro v pre j
      have ⟨w,step⟩ := fits.step (M := M) v
      have := ih w (pre ++ [c]) (each _ _ c c.ctx c.method _ _
        ⟨rfl,rfl,(Call.requests (M := M) c).symm,fits.real,fits.self,M.valid v,M.valid w,step⟩ j)
      simpa using this
  simpa using go h.run h.birth.1 [] (starts _ _ rfl rfl h.born.real h.born.self (M.valid h.birth.1) h.created)

omit M in
theorem Life.mem_outside (h : Life p) (G : Group) (x : Nat) : x ∈ h.outside G ↔ x ∈ G ∧ x ≠ h.me := by simp [Life.outside]

omit M in
theorem gain_nil (G : Group) (t : Address) : gainAlone G t [] = 0 := rfl
omit M in
theorem gain_one_more (G : Group) (t : Address) (cs : List Call) (c : Call) :
    gainAlone G t (cs ++ [c]) = gainAlone G t cs + moved G t c.ctx (c.acts.map (·.said)) := by simp [gainAlone, Entered.gain]

/-- One entry is at most the sum over all of them. -/
theorem Adds.member {f : List Nat → Nat} {n : Nat} (h : Adds [Ty.address] f n) (k : Nat) (fits : k < 2^160) : f [k] ≤ n := by
  simpa using h.le [[k]] (by simp) (by intro ks m; cases List.mem_singleton.mp m; exact keysFit_cons (has_below rfl fits) keysFit_nil)

end Hence.Core.Spec

namespace Hence.Core.Theory
open Lean Meta Elab Tactic

/-- Adds for every sum over accounts that each of them has at most the whole. -/
elab "note_members" : tactic => do
  let mut g ← getMainGoal
  for d in (← g.getDecl).lctx do
    if (← g.withContext do whnfR (← instantiateMVars d.type)).isAppOf ``Spec.Adds then
      if let some e ← g.withContext <| observing? <| mkAppM ``Spec.Adds.member #[.fvar d.fvarId] then
        g := (← g.withContext do g.note `most e).2
  replaceMainGoal [g]

/-- Forgets facts with a product of two unknowns, and sums over accounts. Most steps do not need them, and they cost a prover its time. -/
elab "forget_products" : tactic => do
  let mut g ← getMainGoal
  for d in (← g.getDecl).lctx.foldr (fun d ds => d :: ds) [] do
    let t ← instantiateMVars d.type
    let hard := t.find? fun e => e.isAppOf ``Spec.Adds ||
      (e.isAppOfArity ``HMul.hMul 6 || e.isAppOfArity ``HDiv.hDiv 6) && e.appArg!.hasFVar && (e.appFn!.appArg!.hasFVar || e.isAppOf ``HDiv.hDiv)
    if hard.isSome then g ← g.tryClear d.fvarId
  replaceMainGoal [g]

/-- The fields with one address as their key, in a specification. No other number has an entry there. -/
private def accounts (root : Name) : TacticM (List Name) := do
  let p ← unsafe Meta.evalExpr Core.Spec (mkConst ``Core.Spec) (mkConst (root ++ `spec))
  return p.tables.filterMap fun t => if t.keys == [Spec.Ty.address] then some (.mkSimple (t.name.replace "." "_")) else none

/-- The fields of the state that no method changes, read off from the steps. -/
private def constants (root : Name) : TacticM (List Name) := do
  let state := mkIdent (root ++ `State); let step := mkIdent (root ++ `Step)
  let goal ← Term.elabTermAndSynthesize (← `(∀ a x m xs b, $step a x m xs b → (a : $state) = b)) none
  let g ← mkFreshExprSyntheticOpaqueMVar goal
  let saved ← saveState
  let goals ← Tactic.run g.mvarId! do evalTactic (← `(tactic| (intro a x m xs b s; each_step s)))
  let mut fields := getStructureFields (← getEnv) (root ++ `State) |>.toList
  for g in goals do
    let same ← g.withContext do
      let some (_,a,b) := (← instantiateMVars (← g.getType)).eq? | throwError "an equation expected"
      let mut same := []
      for d in ← getLCtx do
        if let some (_,l,r) := (← instantiateMVars d.type).eq? then
          if let (.const f _,.const f' _) := (l.getAppFn,r.getAppFn) then
            if f == f' && l.getAppArgs == #[b] && r.getAppArgs == #[a] then same := f.componentsRev.head! :: same
      return same
    fields := fields.filter same.contains
  saved.restore
  return fields

/-- The goal as a statement `J` about the parts of the life `h`. -/
private def statement (h : FVarId) (goal : Lean.Expr) : TacticM (Lean.Expr) := do
  let life := mkFVar h
  let parts ← ["calls","now"].mapM fun n => do
    let e ← Term.elabTermAndSynthesize (← `($(mkIdent (← h.getUserName)).$(mkIdent (.mkSimple n)))) none
    instantiateMVars e
  let rec go : List (Lean.Expr) → Array Lean.Expr → Lean.Expr → TacticM Lean.Expr
    | [], xs, e => do
      -- The creation, the state after it and the address of the contract stay the same all the time.
      let mut rest := e
      for n in ["me","creator","start"] do
        rest := (← kabstract rest (← instantiateMVars (← Term.elabTermAndSynthesize (← `($(mkIdent (← h.getUserName)).$(mkIdent (.mkSimple n)))) none))).instantiate1 (mkConst ``True)
      if rest.containsFVar h then throwError "by_calls: the statement uses {life} in a way that the induction does not follow:\n{e}"
      mkLambdaFVars xs e
    | t :: ts, xs, e => do
      let e ← kabstract e t
      withLocalDeclD (.mkSimple ["cs","n"][xs.size]!) (← inferType t) fun x => go ts (xs.push x) (e.instantiate1 x)
  go parts #[] goal

/-- `now` and `start` agree in these fields. -/
private def agree (root : Name) (fields : List Name) (now start : Lean.Expr) : MetaM (List Lean.Expr) :=
  fields.mapM fun f => do mkEq (← mkAppM (root ++ `State ++ f) #[now]) (← mkAppM (root ++ `State ++ f) #[start])

/-- The two goals of the induction for `J`. The goal is `J` without its last `extra` parts. -/
private def induct (g : MVarId) (h : FVarId) (J : Lean.Expr) (extra : Nat) : MetaM (MVarId × MVarId) := g.withContext do
  let t ← mkAppOptM ``Spec.Life.by_calls #[none,none,mkFVar h,J]
  let (xs,_,_) ← forallMetaBoundedTelescope (← inferType t) 2
  let mut proof := mkAppN t xs
  for _ in List.range extra do proof ← mkAppM ``And.left #[proof]
  g.assign (← mkExpectedTypeHint proof (← g.getType))
  return (xs[0]!.mvarId!,xs[1]!.mvarId!)

/-- Tries to prove the goal by induction over the calls of a life. -/
def byCalls : TacticM Unit := do
  let mut g ← getMainGoal
  -- A statement can have a name.
  let mut named := true
  while named do
    let goal := (← instantiateMVars (← g.getType)).consumeMData
    match ← if goal.isForall then pure none else delta? goal with
    | some e => g ← g.replaceTargetDefEq e.headBeta
    | none => named := false
  g ← g.withContext do return (← g.intros).2
  let some h ← g.withContext do (← getLCtx).findDeclM? fun d => do
      return if (← instantiateMVars d.type).isAppOf ``Spec.Life then some d.fvarId else none
    | throwError "by_calls: the statement is not about a life"
  g ← g.rename h `life
  let some spec := (← g.withContext do instantiateMVars (← h.getType)).appArg!.constName?
    | throwError "by_calls: the statement must name the contract, as in `Life Pool.spec`"
  let root := spec.getPrefix
  let fields ← constants root
  let part (n : String) : TacticM Lean.Expr := do
    instantiateMVars (← Term.elabTermAndSynthesize (← `($(mkIdent `life).$(mkIdent (.mkSimple n)))) none)
  let premises ← g.withContext do
    (← getLCtx).foldlM (init := #[]) fun xs d => do
      if d.fvarId != h && (← localDeclDependsOn d h) then return xs.push d.fvarId else return xs
  g := (← g.revert premises).2
  -- What never changes is written as it was at the start. So a group like `[h.now.seller]` is the same all the time.
  unless fields.isEmpty do
    let same ← g.withContext do return mkAndN (← agree root fields (← part "now") (← part "start"))
    let proof ← g.withContext do mkFreshExprSyntheticOpaqueMVar same
    let (starts,each) ← induct proof.mvarId! h (← proof.mvarId!.withContext do statement h same) 0
    let simple ← `(tactic| (intros; simp_all))
    let steps ← `(tactic| (intro cs a c x m xs b turn before; have step := turn.step; clear turn; each_step step <;> first
      | (repeat' apply And.intro) <;> first | with_reducible assumption | omega
      | simp_all))
    unless ← closes starts simple do throwError "by_calls: the first state is not read"
    unless ← closes each steps do throwError "by_calls: the constant fields are not read"
    let (_,g') ← g.withContext do g.note `same (← instantiateMVars proof)
    g := g'
    replaceMainGoal [g]
    evalTactic (← `(tactic| (try simp only [$(mkIdent `same):ident])))
    g ← getMainGoal
    let some d := (← g.getDecl).lctx.findFromUserName? `same | throwError "by_calls"
    g ← g.clear d.fvarId
  replaceMainGoal [g]
  evalTactic (← `(tactic| try simp only [Spec.Life.gain_alone, Spec.Life.gainAfter_alone, Spec.Life.others_alone, Spec.Life.entries_alone,
    List.drop_zero, List.map_eq_nil_iff, List.filter_eq_nil_iff, List.length_map, List.forall_mem_map]))
  -- Of the group only its members count, and the contract is none of them.
  g ← getMainGoal
  let outs ← g.withContext do
    let mut outs := #[]
    let goal ← instantiateMVars (← g.getType)
    let found ← IO.mkRef #[]
    goal.forEach fun e => do if e.isAppOfArity ``Spec.Life.outside 3 && !e.hasLooseBVars then found.modify fun xs => if xs.contains e then xs else xs.push e
    for e in ← found.get do outs := outs.push (e.appArg!)
    return outs
  let hId := mkIdent `life
  for G in outs do
    let G ← g.withContext <| Term.exprToSyntax G
    evalTactic (← `(tactic| (have member := Spec.Life.mem_outside $hId $G; generalize Spec.Life.outside $hId $G = O at member ⊢)))
  g ← getMainGoal
  let J ← g.withContext do statement h (← instantiateMVars (← g.getType))
  let tables := (← accounts root).filter fun f => (J.find? (·.isConstOf (root ++ `State ++ f))).isSome
  let all ← g.withContext do lambdaTelescope J fun xs e => do
    let mut e := e
    for same in ← agree root fields xs[1]! (← part "start") do e := mkAnd e same
    for f in tables do
      let now := mkApp (mkConst (root ++ `State ++ f)) xs[1]!
      let none ← withLocalDeclD `k (mkConst ``Nat) fun k => do
        mkForallFVars #[k] (← mkArrow (← mkAppM ``LE.le #[← mkAppM ``HPow.hPow #[mkNatLit 2,mkNatLit 160],k]) (← mkEq (mkApp now k) (mkNatLit 0)))
      e := mkAnd e none
    mkLambdaFVars xs e
  let (starts,each) ← induct g h all (fields.length + tables.length)
  let mut says := #[]
  unless ← closes starts (← `(tactic| (
      intro c s isCreator isStart real self valid made
      cases made
      rename_i made
      open_step made of $(mkIdent root)
      open_step valid of $(mkIdent root)
      note_members
      simp_all [Spec.gain_nil] <;> first | omega | grind))) do
    says := says.push m!"the creation: could not show the statement"
  let (_,turned) ← each.introN 9 [`cs,`a,`c,`x,`m,`xs,`b,`turn,`before]
  replaceMainGoal [turned]
  let validA := mkIdent `validA; let validB := mkIdent `validB; let asked := mkIdent `asked; let step := mkIdent `step
  evalTactic (← `(tactic| obtain ⟨isCtx,$(mkIdent `isMethod),$asked,real,self,$validA,$validB,$step⟩ := $(mkIdent `turn)))
  evalTactic (← `(tactic| each_step $step))
  for way in ← getGoals do
    let name ← way.withContext do
      let mut name := "a call"
      for d in ← getLCtx do
        if d.userName == `isMethod then if let some (_,_,.lit (.strVal m)) := (← instantiateMVars d.type).eq? then name := m
      return name
    unless ← closes way (← `(tactic| (
        open_step $validA of $(mkIdent root)
        open_step $validB of $(mkIdent root)
        note_members
        subst_vars
        note_sums
        simp only [List.map_cons, List.map_nil] at $asked:ident
        try simp only [Spec.gain_one_more, Spec.moved, $asked:ident]
        clear $asked
        repeat' apply And.intro
        all_goals first
          | with_reducible assumption
          | omega
          | (forget_products; simp_all [Spec.moved, Spec.Request.gain, Spec.Reply.confirms, List.forall_mem_append, or_imp, forall_and] <;> first | omega | grind)
          | (simp_all [Spec.moved, Spec.Request.gain, Spec.Reply.confirms, List.forall_mem_append, or_imp, forall_and] <;> first | omega | grind)))) do
      says := says.push m!"{name}: could not show that this call keeps the statement"
  unless says.isEmpty do throwError "not proved by induction over the calls\n{failed says}"
  setGoals []

@[inherit_doc byCalls] elab "by_calls" : tactic => withGoals <| withMainContext byCalls

end Hence.Core.Theory
