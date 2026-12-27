import Hence.Core.Theory.Tactic
import Hence.Core.Theory.Group
import Hence.Core.Theory.Sums
import Hence.Core.Theory.Within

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

/-! ### Contracts that let others in while they wait -/

/-- The fields that no method writes itself. During a call others can write them, so this is only a guess, and the induction checks it. -/
private def untouched (root : Name) : TacticM (List Name) := do
  let goal ← Term.elabTermAndSynthesize (← `(∀ a x m xs b, $(mkIdent (root ++ `Step)) a x m xs b → (a : $(mkIdent (root ++ `State))) = b)) none
  let g ← mkFreshExprSyntheticOpaqueMVar goal
  let saved ← saveState
  let goals ← Tactic.run g.mvarId! do evalTactic (← `(tactic| (intro a x m xs b s; each_step s)))
  let mut fields := getStructureFields (← getEnv) (root ++ `State) |>.toList
  for g in goals do
    fields ← g.withContext do
      let facts := (← getLCtx).foldl (init := #[]) fun xs d => if let some (_,l,r) := d.type.eq? then xs.push (l,r) else xs
      let states := (← getLCtx).foldl (init := #[]) fun xs d => if d.type.isConstOf (root ++ `State) then xs.push d.fvarId else xs
      -- Every state but the first one has the field from another state.
      return fields.filter fun f =>
        let owner (e : Lean.Expr) := if e.getAppFn.isConstOf (root ++ `State ++ f) then e.getAppArgs[0]? else none
        let taken := facts.filter fun (l,r) => (owner l).any (·.isFVar) && (owner r).any (·.isFVar)
        let written := facts.any fun (l,r) => (owner l).any (·.isFVar) && (owner r).isNone && l.getAppNumArgs == 1
        !written && (states.size ≤ 1 || !taken.isEmpty)
  saved.restore
  return fields

/-- The numbers that are 0 after the creation and after each call, whatever others do while it waits, such as an open loan. -/
private def settled (root : Name) : TacticM (List Name) := do
  let id := mkIdent root; let state := mkIdent (root ++ `State); let valid := mkIdent (root ++ `Valid)
  (← amounts root 0 []).toList.filterM fun f => do
    let field := mkIdent (root ++ `State ++ f)
    let prove (type : Term) (how : TSyntax `tactic) : TacticM Bool := do
      let saved ← saveState
      let g ← mkFreshExprSyntheticOpaqueMVar (← Term.elabTermAndSynthesize type none)
      let ok ← closes g.mvarId! how
      saved.restore
      return ok
    let last ← `(tactic| first | (simp_all; done) | omega | (simp_all; omega))
    unless ← prove (← `(∀ c b, ($(mkIdent (root ++ `model))).Created c [] b → $field b = 0))
      (← `(tactic| (intro c b made; cases made; rename_i made; open_step made of $id; $last:tactic))) do return false
    prove (← `(∀ (a : $state) x m xs b, $valid a → $valid b → $(mkIdent (root ++ `Step)) a x m xs b → $field a = 0 → $field b = 0))
      (← `(tactic| (intro a x m xs b va vb s z; each_step s <;> (open_step vb of $id; $last:tactic))))

/-- What `by_calls` does for a contract with `during`. Between the calls the statement holds for the state and the gain. While a call
waits, the group can be ahead by what is still open, so there the statement is tried with the gain less one or two of the numbers
that are 0 again after each call, and then without any claim. The proof shows that the open methods keep what is claimed. The time
limit counts for each case and not for all of them together. -/
private def byWithin (root : Name) (h : FVarId) (g : MVarId) : TacticM Unit := do
  let limit := (← readThe Core.Context).maxHeartbeats
  let closes (g : MVarId) (t : TSyntax `tactic) := withTheReader Core.Context ({· with maxHeartbeats := limit}) (closes g t)
  withTheReader Core.Context ({· with maxHeartbeats := 0}) do
  let g ← g.withContext do return (← g.intros).2
  replaceMainGoal [g]
  g.withContext do
    let part (n : String) : TacticM Lean.Expr := do
      instantiateMVars (← Term.elabTermAndSynthesize (← `($(mkIdent `life).$(mkIdent (.mkSimple n)))) none)
    let goal ← instantiateMVars (← g.getType)
    -- Who acts: a premise that nobody outside of a group does.
    let mut alone : Option (FVarId × Lean.Expr) := none
    for d in ← getLCtx do
      if d.fvarId != h && (← localDeclDependsOn d h) then
        let t ← instantiateMVars d.type
        match t.eq? with
        | some (_,l,r) =>
          if l.isAppOfArity ``Spec.Life.others 4 && r.isAppOf ``List.nil && alone.isNone then alone := some (d.fvarId,l.getAppArgs[2]!)
          else throwError "by_calls: with `during` this premise cannot be used yet:\n{t}"
        | none => throwError "by_calls: with `during` this premise cannot be used yet:\n{t}"
    let gains ← IO.mkRef (#[] : Array Lean.Expr)
    goal.forEach fun e => do
      if e.isAppOfArity ``Spec.Life.gain 4 && !e.hasLooseBVars then gains.modify fun xs => if xs.contains e then xs else xs.push e
    let gains ← gains.get
    if gains.size > 1 then throwError "by_calls: with `during` a statement can name one gain only"
    let (group,token) ← match gains[0]? with
      | some e => pure (e.getAppArgs[2]!,e.getAppArgs[3]!)
      | none => pure (← Term.elabTermAndSynthesize (← `(([] : Spec.Group))) none,mkNatLit 0)
    let now ← part "now"; let start ← part "start"
    let int := mkConst ``Int
    -- The statement about a state and a gain.
    let says ← withLocalDeclD `a (← inferType now) fun a => withLocalDeclD `n int fun n => do
      let e := (← kabstract goal now).instantiate1 a
      let e ← match gains[0]? with | some x => pure ((← kabstract e x).instantiate1 n) | none => pure e
      let mut rest := e
      for x in ["me","creator","start"] do rest := (← kabstract rest (← part x)).instantiate1 (mkConst ``True)
      if rest.containsFVar h then throwError "by_calls: with `during` a statement can speak about the state now, at the start, and one gain. This one says more:\n{goal}"
      mkLambdaFVars #[a,n] e
    let fields ← untouched root
    let zero ← settled root
    trace[hence.auto] "fields that nobody writes: {fields}, 0 between the calls: {zero}"
    let more (rests : Bool) (a e : Lean.Expr) : TacticM Lean.Expr := do
      let mut e := e
      for same in ← agree root fields a start do e := mkAnd e same
      if rests then for f in zero do e := mkAnd e (← mkEq (← mkAppM (root ++ `State ++ f) #[a]) (mkNatLit 0))
      return e
    let J ← lambdaTelescope says fun xs e => do mkLambdaFVars xs (← more true xs[0]! e)
    let spec := mkConst (root ++ `spec)
    let names ← unsafe Meta.evalExpr (List String) (mkApp (mkConst ``List [0]) (mkConst ``String)) (mkApp (mkConst ``Spec.doors) spec)
    let doors ← Term.elabTermAndSynthesize (← `(Spec.doors $(mkIdent (root ++ `spec)) = $(quote names))) none
    let proof ← mkFreshExprSyntheticOpaqueMVar doors
    unless ← closes proof.mvarId! (← `(tactic| native_decide)) do throwError "by_calls: the open methods are not read"
    let doors ← instantiateMVars proof
    let ctx := mkConst ``Spec.Ctx
    let (P,who) ← match alone with
      | some (f,G) => do
        let P ← Term.elabTermAndSynthesize (← `(fun c : Spec.Ctx => c.sender ∈ Spec.Life.outside $(mkIdent `life) $(← Term.exprToSyntax G))) none
        -- A call of the contract to itself is none of the others, so the premise says nothing about it.
        let never ← mkFreshExprSyntheticOpaqueMVar (← mkEq (← mkAppM ``Spec.neverItself #[spec]) (mkConst ``Bool.true))
        unless ← closes never.mvarId! (← `(tactic| native_decide)) do throwError "by_calls: this contract can call itself, and this method has no induction for that"
        pure (P,← mkAppM ``Spec.Life.only_members #[.fvar f,← instantiateMVars never])
      | none => do
        let P := mkLambda `c .default ctx (mkConst ``True)
        let entries ← Term.elabTermAndSynthesize (← `(∀ e ∈ Spec.Life.entries $(mkIdent `life), (fun _ : Spec.Ctx => True) e.ctx)) none
        pure (P,← forallTelescope entries fun xs _ => mkLambdaFVars xs (mkConst ``True.intro))
    let step := mkIdent `step; let kind := mkIdent `kind; let id := mkIdent root
    let cheap ← `(tactic| (
      open_step $(mkIdent `validA) of $id
      open_step $(mkIdent `validB) of $id
      note_members
      simp [Spec.Through, Spec.paidIn, Spec.Request.gain, Spec.Reply.confirms, Spec.ether] at *
      first | done | omega | (simp_all; done) | ((try simp_all); (repeat' split) <;> omega)))
    let full ← `(tactic| (
      open_step $(mkIdent `validA) of $id
      open_step $(mkIdent `validB) of $id
      note_members
      simp [Spec.Through, Spec.paidIn, Spec.Request.gain, Spec.Reply.confirms, Spec.ether] at *
      first | done | omega | (simp_all; done) | ((try simp_all); (repeat' split) <;> omega) | ((try simp_all); grind)))
    -- One of the two goals about the calls, with what was not shown.
    let calls (last : TSyntax `tactic) (g : MVarId) (open_ quick : Bool) : TacticM (Array MessageData) := do
      let g ← if open_ then g.withContext do
          let r ← mkFreshExprSyntheticOpaqueMVar (← inferType doors)
          r.mvarId!.assign doors
          return (← g.note `openMethods r).2
        else pure g
      replaceMainGoal [g]
      evalTactic (← `(tactic| intro a c m xs b n $(mkIdent `validA) $(mkIdent `validB) real self isBy $kind:ident $step:ident before))
      evalTactic (← `(tactic| each_step $step))
      let mut out := #[]
      let mut told := []
      for way in ← getGoals do
        let name := match ← way.getTag with | .str _ m => m | _ => "a call"
        if open_ && !names.contains name then
          if ← closes way (← `(tactic| (rw [$(mkIdent `openMethods):ident] at $kind:ident; simp at $kind:ident))) then continue
        unless ← closes way last do
          -- A method with a choice has several cases.
          if told.contains name then continue
          told := name :: told
          out := out.push (if open_ then m!"{name}: others can call it during another call, and it was not shown that it keeps the statement there"
            else m!"{name}: could not show that this call keeps the statement")
          if quick then return out
      return out
    let sets := [some []] ++ zero.map (some [·]) ++ [none] ++ (zero.flatMap fun x => (zero.filter (x.toString < ·.toString)).map (some [x,·]))
    let tries := sets.map (·,cheap,true) ++ sets.map (·,full,true) ++ [(some [],full,false)]
    let saved ← saveState
    let mut found := #[]
    for (less,last,quick) in tries do
      saved.restore
      let K ← lambdaTelescope says fun xs _ => do
        let mut n := xs[1]!
        for f in less.getD [] do n ← mkAppM ``HSub.hSub #[n,← mkAppOptM ``Nat.cast #[int,none,← mkAppM (root ++ `State ++ f) #[xs[0]!]]]
        mkLambdaFVars xs (← more false xs[0]! (← if less.isSome then instantiateMVars (mkAppN says #[xs[0]!,n]).headBeta else pure (mkConst ``True)))
      let t ← mkAppOptM ``Spec.Life.by_within #[none,none,mkFVar h,group,token,J,K,P,who]
      let (xs,_,_) ← forallMetaBoundedTelescope (← inferType t) 3
      let mut proof := mkAppN t xs
      for _ in List.range (fields.length + zero.length) do proof ← mkAppM ``And.left #[proof]
      let mut says := #[]
      unless ← closes xs[0]!.mvarId! (← `(tactic| (
          intro s isStart valid made
          cases made
          rename_i made
          open_step made of $id
          open_step valid of $id
          note_members
          try simp only [Spec.Life.paid_nothing $(mkIdent `life) rfl, Int.neg_zero]
          simp_all [Spec.paidIn] <;> first | omega | grind))) do
        says := says.push m!"the creation: could not show the statement"
      if says.isEmpty || !quick then says := says ++ (← calls last xs[1]!.mvarId! true quick)
      if says.isEmpty || !quick then says := says ++ (← calls last xs[2]!.mvarId! false quick)
      if says.isEmpty then
        g.assign (← mkExpectedTypeHint (← instantiateMVars proof) goal)
        setGoals []
        return
      found := says
    saved.restore
    throwError "not proved by induction over the calls and what others do during them\n{failed found}"

/-- Tries to prove the goal by induction over the calls of a life. -/
def byCalls : TacticM Unit := do
  let mut g ← getMainGoal
  -- A statement can have a name.
  let mut named := true
  while named do
    let goal := (← instantiateMVars (← g.getType)).consumeMData
    -- `≤` and the like are operations of a type class and stay as they are.
    let operation ← match goal.getAppFn.constName? with | some n => pure (← getProjectionFnInfo? n).isSome | none => pure false
    match ← if goal.isForall || operation then pure none else delta? goal with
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
  if (← g.withContext do synthInstance? (← mkAppM ``Spec.OneCallAtATime #[mkConst (root ++ `spec)])).isNone then
    byWithin root h g
    return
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
    working "what never changes"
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
  -- What the creator has paid in stays in the statement only if the constructor takes ether.
  evalTactic (← `(tactic| try simp only [Spec.Life.paid_nothing $(mkIdent `life) rfl, Int.sub_zero]))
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
  working "the creation"
  unless ← closes starts (← `(tactic| (
      intro c s isCreator isStart real self valid made
      cases made
      rename_i made
      open_step made of $(mkIdent root)
      open_step valid of $(mkIdent root)
      note_members
      simp_all [Spec.gain_nil, Spec.paidIn] <;> first | omega | grind))) do
    says := says.push m!"the creation: could not show the statement"
  let (_,turned) ← each.introN 9 [`cs,`a,`c,`x,`m,`xs,`b,`turn,`before]
  replaceMainGoal [turned]
  let validA := mkIdent `validA; let validB := mkIdent `validB; let asked := mkIdent `asked; let step := mkIdent `step
  evalTactic (← `(tactic| obtain ⟨isCtx,$(mkIdent `isMethod),$asked,real,self,$validA,$validB,$step⟩ := $(mkIdent `turn)))
  working "the ways through the methods"
  evalTactic (← `(tactic| each_step $step))
  let mut told := []
  for way in ← getGoals do
    let name ← way.withContext do
      let mut name := "a call"
      for d in ← getLCtx do
        if d.userName == `isMethod then if let some (_,_,.lit (.strVal m)) := (← instantiateMVars d.type).eq? then name := m
      return name
    working name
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
      -- A method with a choice has several ways, and one line for it is enough.
      unless told.contains name do
        told := name :: told
        says := says.push m!"{name}: could not show that this call keeps the statement"
  unless says.isEmpty do throwError "not proved by induction over the calls\n{failed says}"
  setGoals []

@[inherit_doc byCalls] elab "by_calls" : tactic => withGoals <| withMainContext byCalls

end Hence.Core.Theory
