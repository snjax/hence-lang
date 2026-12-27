import Hence.Core.Theory.Solvent
import Hence.Core.Theory.Calls
import Hence.Core.Theory.Level
import Hence.Core.Theory.Tactic

/-! Trades along a curve that the source declares. The steps below know no curve, only what an import looks like. -/
namespace Hence.Core.Theory
open Lean Elab Tactic Meta Spec Spec.Level

/-- One goal for each value of a key that is below a small number, such as a member of an `enum`. -/
elab "each_key" : tactic => withMainContext do
  let mut keys : Array (Name × Nat) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let (``LT.lt,#[ty,_,.fvar v,n]) := (← instantiateMVars d.type).getAppFnArgs then
      if ty.isConstOf ``Nat then
        if let some n ← (Meta.evalNat n).run then
          let name ← v.getUserName
          if n ≤ 8 && !keys.any (·.1 == name) && !name.hasMacroScopes then keys := keys.push (name,n)
  for (v,n) in keys do
    let v := mkIdent v
    let is ← (Array.range n).mapM fun k => `($v = $(Lean.quote k))
    let some last := is.back? | continue
    let any ← is.pop.foldrM (init := last) fun x r => `($x ∨ $r)
    evalTactic (← `(tactic| all_goals (have key : $any := by omega)))
    for _ in [1:n] do evalTactic (← `(tactic| all_goals try (rcases key with key | key)))
    evalTactic (← `(tactic| all_goals try subst key))

/-- Keeps the hypotheses that `keep` accepts, and what they need. -/
def keepOnly (g : MVarId) (keep : LocalDecl → MetaM Bool) : MetaM MVarId := g.withContext do
  let mut drop := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← isProp d.type then unless ← keep d do drop := drop.push d.fvarId
  g.tryClearMany drop

/-- A comparison with a curve of the source. -/
def isLevel (root : Name) (e : Lean.Expr) : Bool :=
  (e.find? fun e => e.constName?.any fun n => root.isPrefixOf n && ["le","ge","lt","gt","eq"].contains (n.getString!) && n.getPrefix != root ++ `State).isSome

elab "forget_levels " root:ident : tactic => do
  replaceMainGoal [← keepOnly (← getMainGoal) fun d => return !isLevel root.getId d.type]

/-- `x*y/c` is at most `x` if `y` is at most `c`. `omega` takes the numbers from here. -/
theorem part_le {x y c : Nat} (h : y ≤ c) : x*y/c ≤ x :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm c]; exact Nat.mul_le_mul_left _ h)
theorem part_le' {x y c : Nat} (h : x ≤ c) : x*y/c ≤ y := Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ h)

/-- Tells `omega` what it cannot see about each `x*y/c`. -/
elab "note_parts" : tactic => withMainContext do
  let found ← IO.mkRef (#[] : Array Lean.Expr)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless ← isProp d.type do continue
    (← instantiateMVars d.type).forEach fun e => do
      if e.hasLooseBVars then return
      if e.isAppOfArity ``HDiv.hDiv 6 then
        if (e.getArg! 4).isAppOfArity ``HMul.hMul 6 then unless (← found.get).contains e do found.modify (·.push e)
  let mut g ← getMainGoal
  for e in ← found.get do
    let p := e.getArg! 4
    for (l,y) in [(``part_le,p.getArg! 5),(``part_le',p.getArg! 4)] do
      let claim ← g.withContext do mkFreshExprMVar (← mkAppM ``LE.le #[y,e.getArg! 5])
      if ← closes claim.mvarId! (← `(tactic| omega)) then
        g := (← g.withContext do
          g.note `part (← mkAppOptM l #[p.getArg! 4,p.getArg! 5,e.getArg! 5,← instantiateMVars claim])).2
  replaceMainGoal [g]

/-- Replaces the names that the source gives to values of the state, such as `x[0] = reserve[0]`. Results of calculations keep theirs. -/
elab "open_names" : tactic => do
  let mut g ← getMainGoal
  repeat
    let next ← g.withContext do
      (← getLCtx).findDeclM? fun d => do
        if d.isImplementationDetail then return none
        let some (ty,.fvar x,r) := (← instantiateMVars d.type).eq? | return none
        unless ty.isConstOf ``Nat do return none
        let used := (collectFVars {} r).fvarIds
        if used.contains x then return none
        if ← used.anyM fun f => return (← f.getType).isConstOf ``Nat then return none
        return some x
    let some x := next | break
    g ← subst g x
  replaceMainGoal [g]

/-- What a method compares with a curve: the curve, the balances and the parameter. -/
structure Along where
  curve : Name
  /-- Functions of the state. -/
  coins : Array Lean.Expr
  params : Nat

/-- The balances in the state before the call for which the method asks the level. -/
def along (root method : Name) (tokens : Nat) : TacticM Along := do
  let state := Lean.Expr.const (root ++ `State) []
  let nat := Lean.Expr.const ``Nat []
  let start ← saveState
  let found ← withLocalDeclsD #[(`a,fun _ => return state),(`b,fun _ => return state),(`c,fun _ => return Lean.Expr.const ``Spec.Ctx []),
      (`xs,fun _ => mkAppM ``List #[mkApp (.const ``Spec.Asked []) state])] fun xs => do
    let step := mkAppN (.const (root ++ `Step) []) #[xs[0]!,xs[2]!,.lit (.strVal method.getString!),xs[3]!,xs[1]!]
    withLocalDeclD `s step fun _ => do
      let g := (← mkFreshExprMVar (Lean.Expr.const ``False [])).mvarId!
      for g in ← Tactic.run g (do evalTactic (← `(tactic| each_step $(mkIdent `s))); evalTactic (← `(tactic| open_names))) do
        let r ← g.withContext do
          for d in ← getLCtx do
            let t ← instantiateMVars d.type
            let some n := t.getAppFn.constName? | continue
            unless root.isPrefixOf n && n.getString! == "le" do continue
            let args := t.getAppArgs
            let coins := args.extract 0 tokens
            if args.size < tokens+1 || args.size > tokens+2 then continue
            if ← coins.anyM fun e => do return !(← isDefEq (← inferType e) nat) || (collectFVars {} e).fvarIds != #[xs[0]!.fvarId!] then continue
            return some {curve := n.getPrefix, coins := ← coins.mapM fun e => mkLambdaFVars #[xs[0]!] e, params := args.size-tokens-1}
          return none
        if r.isSome then return r
      return none
  start.restore
  let some x := found | throwError "{method.getString!} compares no curve of the source with the reserves"
  return x

/-- The amount in the state from which a balance is calculated. -/
def reserveIn (root : Name) (coin : Lean.Expr) : MetaM (Option Lean.Expr) := lambdaTelescope coin fun xs b => do
  let some e := b.find? fun e => e.getAppFn.constName?.any (fun n => (root ++ `State).isPrefixOf n) && e.getAppArgs[0]? == some xs[0]! | return none
  let e := if (← inferType e).isForall then (b.find? fun x => x.isApp && x.appFn! == e).getD e else e
  return some (← mkLambdaFVars xs e)

/-- `omega` does not open an `if`. -/
theorem is_ite {p : Prop} [Decidable p] {x a b : Nat} : x = (if p then a else b) ↔ (p → x = a) ∧ (¬p → x = b) := by
  split <;> simp_all

/-- The equations for whole tables, at the first keys. -/
elab "note_entries " n:num : tactic => withMainContext do
  let mut g ← getMainGoal
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let .forallE _ ty b _ := ← instantiateMVars d.type then
      if ty.isConstOf ``Nat && b.isAppOfArity ``Eq 3 then
        for k in [0:n.getNat] do
          let k := mkNatLit k
          g := (← g.withContext do g.note `entry (.app d.toExpr k) (some (← Core.betaReduce (b.instantiate1 k)))).2
  replaceMainGoal [g]

/-- The quantities in a statement: numbers with a name, and entries of a state. -/
partial def quantities (e : Lean.Expr) (seen : Array Lean.Expr := #[]) : MetaM (Array Lean.Expr) := do
  let add := if seen.contains e then seen else seen.push e
  match e with
  | .mdata _ e => quantities e seen
  | .fvar _ => return if (← inferType e).isConstOf ``Nat then add else seen
  | .app .. =>
    if let some n := e.getAppFn.constName? then
      if (← getEnv).isProjectionFn n && !(← isInstance n) && !["HAdd","HMul","HSub","HDiv","HPow","OfNat","LE","LT"].contains n.getPrefix.toString then
        if (← inferType e).isConstOf ``Nat then return add
    e.getAppArgs.foldlM (fun s x => quantities x s) seen
  | .forallE _ p q _ => if q.hasLooseBVars then return seen else quantities q (← quantities p seen)
  | _ => return seen

/-- Keeps what is about the quantities of the goal and of `h`, and about those from which they are calculated. -/
elab "relevant " h:ident : tactic => withMainContext do
  let g ← getMainGoal
  let mut facts := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if (← isProp t) && !t.hasLooseBVars then facts := facts.push (d.fvarId,t)
  let from_ ← getFVarId h
  let mut known ← quantities (← instantiateMVars (← g.getType)) (← quantities (← instantiateMVars (← from_.getType)))
  let mut keep := #[from_]
  let mut more := true
  while more do
    more := false
    for (f,t) in facts do
      if let some (_,l,r) := t.eq? then
        if known.contains l && !keep.contains f then
          known ← quantities r known; keep := keep.push f; more := true
  let kept := keep
  let all := known
  let g ← keepOnly g fun d => do
    if kept.contains d.fvarId then return true
    let q ← quantities (← instantiateMVars d.type)
    return !q.isEmpty && q.all all.contains
  replaceMainGoal [g]

/-- Keeps the facts that are about the same state as `x` and nothing else. -/
elab "state_facts " x:term:max : tactic => withMainContext do
  let used := (collectFVars {} (← instantiateMVars (← Term.elabTerm x none))).fvarIds
  let g ← keepOnly (← getMainGoal) fun d => return (collectFVars {} (← instantiateMVars d.type)).fvarIds.all used.contains
  replaceMainGoal [g]

/-- For a goal `Rises le ge (B a) (B b)`: finds the level that the method has rounded up, and the balances with which it is reached
again. What the trade leaves in the contract is no less than these. `law` has the laws of the curve and `param` its parameter. -/
elab "rises_along " root:ident law:ident param:term:max n:num : tactic => do
  evalTactic (← `(tactic| (simp only [$(mkIdent (root.getId ++ `Valid)):ident] at *; note_parts; open_names)))
  let g ← getMainGoal
  let pair ← g.withContext do
    let mut les := #[]; let mut ges := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      let some c := t.getAppFn.constName? | continue
      unless root.getId.isPrefixOf c && t.getAppNumArgs > n.getNat do continue
      if c.getString! == "le" then les := les.push (d,t)
      if c.getString! == "ge" then ges := ges.push (d,t)
    for (d,t) in les do
      for (e,u) in ges do
        if t.getAppFn.constName!.getPrefix == u.getAppFn.constName!.getPrefix && t.getAppArgs.extract n.getNat == u.getAppArgs.extract n.getNat then
          return some (d.fvarId,e.fvarId,t)
    return none
  let xs := (Array.range n.getNat).map fun i => mkIdent (.mkSimple s!"x{i}")
  let ys := (Array.range n.getNat).map fun i => mkIdent (.mkSimple s!"y{i}")
  let all (ps : Array Term) : TacticM Term := do
    let some p := ps.back? | throwError "no balances"
    ps.pop.foldrM (init := p) fun p q => `($p ∧ $q)
  let grown ← all (← (xs.zip ys).mapM fun (x,y) => `($x ≤ $y))
  let some (l,h,t) := pair | do
    -- The method takes no level. Then it only pays in.
    let goal := (← Core.betaReduce (← instantiateMVars (← (← getMainGoal).getType))).cleanupAnnotations
    let (``Rises,#[_,below,over,_,_]) := goal.getAppFnArgs | throwError "the level of two states expected, not {goal}"
    let below ← Term.exprToSyntax below; let over ← Term.exprToSyntax over
    evalTactic (← `(tactic| (
      have rises : ∀ $xs* $ys*, $grown → Rises $below $over (pick (n := $n) [$xs,*]) (pick (n := $n) [$ys,*]) := by
        intro $xs* $ys* h
        exact .inl (by simp only [Fin.forall_fin_succ]; simp; omega)
      refine rises $(← xs.mapM fun _ => `(_))* $(← xs.mapM fun _ => `(_))* ?_
      clear rises
      forget_levels $root
      note_entries $n
      omega)))
    return
  let g ← g.rename l `low
  let g ← g.rename h `high
  replaceMainGoal [g]
  let low := mkIdent `low; let high := mkIdent `high
  g.withContext do
    if t.getAppNumArgs == n.getNat+2 then
      let p ← Term.exprToSyntax (t.getArg! n.getNat)
      evalTactic (← `(tactic| (have same : $p = $param := by first | rfl | (state_facts $param; simp [*]; done) | (state_facts $param; omega)
                               try rw [same] at $low:ident $high:ident)))
  let curve ← `(ident| $(mkIdent (t.getAppFn.constName!.getPrefix ++ `le)))
  let above ← `(ident| $(mkIdent (t.getAppFn.constName!.getPrefix ++ `ge)))
  -- In variables. With the amounts of the contract the kernel would compare numbers such as 10^12 by counting.
  let names (s : String) := (Array.range n.getNat).map fun i => mkIdent (.mkSimple s!"{s}{i}")
  let ms := names "m"
  let pos ← all (← xs.mapM fun x => `(0 < $x))
  let kept ← all (← (ms.zip ys).mapM fun (m,y) => `($m ≤ $y))
  let given ← if t.getAppNumArgs == n.getNat+2 then pure #[param] else pure #[]
  let D := mkIdent `D
  let goal := (← Core.betaReduce (← instantiateMVars (← (← getMainGoal).getType))).cleanupAnnotations
  let (``Rises,#[_,below,over,_,_]) := goal.getAppFnArgs | throwError "the level of two states expected, not {goal}"
  let below ← Term.exprToSyntax below; let over ← Term.exprToSyntax over
  evalTactic (← `(tactic| (
    have rises : ∀ $xs* $ms* $ys* $D, $pos → $curve $xs* $given* $D → $above $ms* $given* $D → (¬ $grown → $kept) →
        Rises $below $over (pick (n := $n) [$xs,*]) (pick (n := $n) [$ys,*]) := by
      intro $xs* $ms* $ys* D p l h rest
      refine Laws.rises (x := pick [$xs,*]) (y := pick [$ys,*]) (m := pick [$ms,*]) $law ?_ l h ?_
      · simp only [Fin.forall_fin_succ]; simp; omega
      · intro q
        have r := rest fun q' => q (by simp only [Fin.forall_fin_succ]; simp; omega)
        simp only [Fin.forall_fin_succ]; simp; omega
    refine rises $(← xs.mapM fun _ => `(_))* $(← xs.mapM fun _ => `(_))* $(← xs.mapM fun _ => `(_))* _ (by omega) $low $high fun grown => ?_
    clear rises
    forget_levels $root
    note_entries $n
    each_key <;> first
      | contradiction
      | (try simp only [reduceIte, Nat.reduceEqDiff, Nat.one_ne_zero, Nat.zero_ne_one, Nat.div_one, Nat.mul_one] at *
         relevant grown
         try simp only [is_ite] at *
         omega))))

/-- The laws of a curve of `n` balances `x 0`, `x 1`, …, opened to its inequalities, for the parameter `A`, which `h` says is positive.
StableSwap can be written in many ways, so it is recognized by calculation. -/
elab "curve_laws " A:term:max h:term:max n:num : tactic => do
  let k := n.getNat
  let xs ← (Array.range k).mapM fun i => `(x $(Lean.quote i))
  let some x := xs[0]? | throwError "no balances"
  let sum ← xs.toList.tail.foldlM (init := x) fun a b => `($a + $b)
  let product ← xs.toList.tail.foldlM (init := x) fun a b => `($a * $b)
  let start ← saveState
  if ← closes (← getMainGoal) (← `(tactic| level_laws $h)) then return
  for m in [1,k,k^(k-1),k^k] do
    start.restore
    let c ← if m = 1 then pure A else `($(Lean.quote m) * $A)
    if ← closes (← getMainGoal) (← `(tactic| (
        refine Laws.same (le' := fun x D => Level.Below $(Lean.quote (k+1)) $c ($sum) ($(Lean.quote (k^k)) * ($product)) D)
          (ge' := fun x D => Level.Above $(Lean.quote (k+1)) $c ($sum) ($(Lean.quote (k^k)) * ($product)) D) (by level_laws $h) ?_ ?_
        all_goals
          intro x D
          simp only [Level.Above, Level.Below]
          constructor <;> intro e <;> grind))) then return
  start.restore
  throwError "no law of this curve is known"

/-- Trades along a curve of the source, by these methods. -/
def autoCurve (root : Name) (tokens methods : Lean.Expr) : TacticM Unit := do
  let count := (tokens.listLit?.map (·.2.length)).getD 0
  let some (_,ms) := methods.listLit? | throwError "the names of methods expected"
  let ms ← ms.mapM fun m => match m with | .lit (.strVal s) => pure (Name.mkSimple s) | _ => throwError "the name of a method expected"
  for m in ms do unless (← getEnv).contains (root ++ m) do throwError "{root} has no method {m}"
  let some first := ms.head? | throwError "the names of methods expected"
  let k ← along root first count
  let own ← k.coins.mapM fun c => do
    let some r ← reserveIn root c | throwError "{first} takes the level of something that is no reserve"
    return r
  let n := Syntax.mkNatLit count
  let entries (fs : Array Lean.Expr) (s : TSyntax `ident) : TacticM Term := do
    let xs ← fs.mapM fun f => do `($(← Term.exprToSyntax f) $s)
    `(([$xs,*] : List Nat))
  let curve (word : Name) : TacticM Term := do
    let xs ← (Array.range count).mapM fun i => `(x $(Lean.quote i))
    if k.params = 0 then `(fun _ x D => $(mkIdent (k.curve ++ word)) $xs* D) else `(fun A x D => $(mkIdent (k.curve ++ word)) $xs* A D)
  let valid := mkIdent (root ++ `Valid)
  let le := mkIdent (k.curve ++ `le); let ge := mkIdent (k.curve ++ `ge)
  let rootId := mkIdent root
  let mut says : Array MessageData := #[]
  let start ← saveState
  -- The parameter is a field of the state that stays positive.
  let fields ← if k.params = 0 then pure #[(← `(fun _ => 1),"")] else
    (← amounts root 0 []).mapM fun f => return ((mkIdent (root ++ `State ++ f) : Term),f.getString!)
  for (A,_) in fields do
    start.restore
    says := #[]
    evalTactic (← `(tactic| refine no_arbitrage_of_level (n := $n) (R := fun i s => pick $(← entries own (← `(ident| s))) i) (A := $A)
      (B := fun s k => pick $(← entries k.coins (← `(ident| s))) k) (le := $(← curve `le)) (ge := $(← curve `ge)) ?laws ?scaled ?back ?books ?keeps))
    let [laws,scaled,back,books,keeps] ← getGoals | throwError "five goals expected"
    let lawful ← `(tactic| (
      intro a v
      replace v : $valid a := v
      have h : 0 < $A a := by first | exact Nat.one_pos | (simp only [$valid:ident] at v; omega)
      unfold $le $ge
      curve_laws ($A a) h $n))
    unless ← closes laws lawful do says := says.push m!"{k.curve.getString!}: is no curve with a known law, or its parameter can be 0"; continue
    unless ← closes scaled (← `(tactic| (intro a b h; simp [Fin.forall_fin_succ] at h ⊢; omega))) do says := says.push m!"the balances do not grow with the reserves"
    unless ← closes back (← `(tactic| (intro a b h; simp [Fin.forall_fin_succ] at h ⊢; omega))) do says := says.push m!"the balances do not show the reserves"
    -- One goal for each method, in their order.
    let split ← `(tactic| (
      intro a c m xs b s k
      simp only [List.mem_cons,List.not_mem_nil,or_false] at k
      repeat' (refine Or.elim k (fun k => ?_) (fun k => ?_))
      all_goals (subst k; revert a c xs b s)))
    let each (g : MVarId) (t : TSyntax `tactic) (says : String) : TacticM (Array MessageData) := do
      let gs ← Tactic.run g (evalTactic split)
      unless gs.length == ms.length do throwError "one goal for each method expected"
      let mut out := #[]
      for (g,m) in gs.zip ms do unless ← closes g t do out := out.push m!"{m}: {says}"
      return out
    let (_,books) ← books.intro `G
    says := says ++ (← each books (← `(tactic| (
      intro a c xs b s v w out mem
      replace v : $valid a := v
      simp only [$valid:ident] at v
      each_step s
      all_goals
        name_choices
        forget_values
        forget_levels $rootId
        subst_vars
        note_different
        each_key <;> first
          | contradiction
          | (simp [Fin.forall_fin_succ, moved, Request.gain, Reply.confirms, *] <;> first | omega | (simp at *; omega))))) "could not show that a caller gets at most what the reserves lose")
    says := says ++ (← each keeps (← `(tactic| (
      intro a c xs b s v w
      have law : Laws $n ($(← curve `le) ($A a)) ($(← curve `ge) ($A a)) := by
        have v : $valid a := v
        have h : 0 < $A a := by first | exact Nat.one_pos | (simp only [$valid:ident] at v; omega)
        unfold $le $ge
        curve_laws ($A a) h $n
      each_step s
      all_goals
        refine ⟨by simp [*], by first | assumption | simp [*], ?_⟩
        replace v : $valid a := v
        name_choices
        rises_along $rootId law ($A a) $n))) s!"could not show that {k.curve.getString!} never falls")
    if says.isEmpty then setGoals []; return
    break
  start.restore
  throwError "not proved. Tried: trades along the curve {k.curve.getString!}\n{failed says}"

/-- Tries the ready theorems, and for any other statement an induction over the calls. The message says what was tried and what is missing. -/
def autoHence : TacticM Unit := withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  if [``Spec.NoArbitrage,``Spec.NoArbitrageBy,``Spec.NoInflation].any goal.isAppOf then
    let spec := goal.getAppArgs[0]!
    if (← synthInstance? (← mkAppM ``Spec.OneCallAtATime #[spec])).isNone then
      throwError "{← importOf goal} lets others in while it waits (`during`). The ready theorems do not cover such a contract yet"
  match goal.getAppFnArgs with
  | (``Spec.NoArbitrage,_) => autoPool
  | (``Spec.NoInflation,#[_,_,asset,deposit,few]) =>
    let .lit (.strVal deposit) := deposit | throwError "the name of a method expected"
    let some few ← (Meta.evalNat few).run | throwError "a number of deposits expected"
    autoVault (← importOf goal) asset deposit few
  | (``Spec.NoArbitrageBy,#[_,_,tokens,methods,_]) => autoCurve (← importOf goal) tokens methods
  | (``Spec.Together.solvent,_) => evalTactic (← `(tactic| solvent_law))
  -- Any other statement about a life: induction over its calls.
  | _ => byCalls

@[inherit_doc autoHence] elab "auto_hence" : tactic => withGoals <| try autoHence finally working "done"

end Hence.Core.Theory
