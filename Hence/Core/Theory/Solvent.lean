import Hence.Core.Theory.AtMost
import Hence.Core.Theory.Covered
import Hence.Core.Theory.Numbers
import Hence.Core.Theory.Holdings

/-!
A contract can pay all its users at once. What it owes them stands in one record for each user, and usually no field adds that up. So the
statement is about every finite group of users, see `AddsAtMost`, and `Together.backed` carries it through a history. Here is the
step: no call makes the contract owe more than its requests bring in.
-/
namespace Hence.Core.Spec.Together
variable {ι : Type} [DecidableEq ι] {p : ι → Core.Spec} [M : ∀ i, Model (p i)] [Family p]

/-- **The contract `i` can always pay everybody what it owes them in the token `j`**: for every finite group of users, what `owed` says adds
    up to at most its balance there. It speaks of the moments between two calls from outside. -/
def solvent (h : Together p) (i j : ι) [T : HasBalances (p j)] (owed : (M i).State → Address → Nat) : Prop :=
  Solvent (owed (h.life i).now) (T.balance (h.life j).now (h.me i))

/-- Reports show it as it was written. -/
@[app_unexpander Hence.Core.Spec.Together.solvent] def solvent.short : Lean.PrettyPrinter.Unexpander
  | `($_ $h:ident $i:ident $j:ident $owed) => do
    let dot (x : Lean.TSyntax `ident) : Lean.PrettyPrinter.UnexpandM (Lean.TSyntax `term) := `(.$(Lean.mkIdent (.mkSimple x.getId.getString!)))
    `($(Lean.mkIdent (h.getId ++ `solvent)) $(← dot i) $(← dot j) $owed)
  | _ => throw ()

end Hence.Core.Spec.Together

namespace Hence.Core.Theory
open Lean Meta Elab Tactic
open Hence.Core.Spec

private theorem gets_if (p : Prop) [Decidable p] (k n l : Nat) : ((k:Int) + (if p then 0 else (n:Int)) ≤ l) = (k + (if p then 0 else n) ≤ l) := by
  apply propext; split <;> omega
private theorem pays_if (p : Prop) [Decidable p] (k n l : Nat) : ((k:Int) + (if p then 0 else -(n:Int)) ≤ l) = (k ≤ l + if p then 0 else n) := by
  apply propext; split <;> omega
private theorem stays (k l : Nat) : ((k:Int) + 0 ≤ l) = (k ≤ l) := by apply propext; omega

/-- A debt as a formula: names that the author has given to it or to its parts are written out. -/
private partial def written (e : Lean.Expr) : MetaM Lean.Expr := do
  let e := (← instantiateMVars e).consumeMData.headBeta
  if let .lam x t b i := e then return ← withLocalDecl x i t fun v => do mkLambdaFVars #[v] (← written (b.instantiate1 v))
  if [``HAdd.hAdd,``HSub.hSub,``HMul.hMul,``HDiv.hDiv,``ite,``OfNat.ofNat,``HPow.hPow].any e.isAppOf then return e
  match e.getAppFn with
  | .const n _ =>
    if (← isProjectionFn n) then return e
    match ← unfoldDefinition? e with
    | some e => written e
    | none => return e
  | _ => return e

/-- The records that the call changes: `e` for each `b.F k = if k = e then …`. -/
private def touched (b : FVarId) : MetaM (Array Lean.Expr) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    out ← forallTelescope (← instantiateMVars d.type) fun ks t => do
      let some (_,l,r) := t.eq? | return out
      unless ks.size == 1 && l.getAppArgs.any (·.isFVarOf b) && l.getAppArgs.back! == ks[0]! do return out
      let found ← IO.mkRef #[]
      r.forEach fun r => do
        let (``ite,#[_,p,_,_,_]) := r.getAppFnArgs | return
        let some (_,x,e) := p.eq? | return
        if x == ks[0]! && !e.containsFVar ks[0]!.fvarId! && !e.hasLooseBVars then found.modify (·.push e)
      let mut out := out
      for e in ← found.get do unless ← out.anyM (isDefEq · e) do out := out.push e
      return out
  return out

/-- What a record that the call does not touch gets at most: for each product of a field that a `sum` invariant adds up, how much the other
    factor grows, times the field. With it comes the proof of what this adds up to. -/
private def growth (a b : FVarId) (tys f : Lean.Expr) : MetaM Lean.Expr := do
  let mut all : Option Lean.Expr := none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let (``Adds,#[ts,w,_]) := (← instantiateMVars d.type).getAppFnArgs | continue
    unless ← isDefEq ts tys do continue
    let factors ← lambdaTelescope f fun ks body => do
      let field := (mkAppN w ks).headBeta
      let found ← IO.mkRef #[]
      body.forEach fun e => do
        let (``HMul.hMul,#[_,_,_,_,x,y]) := e.getAppFnArgs | return
        for (x,y) in [(x,y),(y,x)] do
          if x == field && !(ks.any fun k => y.containsFVar k.fvarId!) && !y.hasLooseBVars then found.modify (·.push y)
      found.get
    for y in factors do
      unless y.containsFVar a do continue
      let grows ← mkAppM ``HSub.hSub #[y.replaceFVar (.fvar a) (.fvar b),y]
      let one ← mkAppM ``Adds.times #[grows,d.toExpr]
      all := some (← match all with | none => pure one | some p => mkAppM ``Adds.plus #[p,one])
  match all with
  | some p => return p
  | none => mkAppM ``Adds.zero #[tys]

/-- One case for each way in which two of the touched records are the same. -/
private partial def apart (es : Array Lean.Expr) (i j : Nat) (g : MVarId) (k : Array Lean.Expr → MVarId → TacticM (List MVarId)) : TacticM (List MVarId) := g.withContext do
  if j ≥ es.size then return ← k es g
  if i ≥ j then return ← apart es 0 (j+1) g k
  let (same,other) ← g.byCases (← mkEq es[j]! es[i]!) `same
  -- Mostly a require has already excluded it.
  let same ← Tactic.run same.mvarId (evalTactic (← `(tactic| try (exfalso; simp_all; done))))
  let sames ← same.mapM fun g => apart (es.eraseIdx! j) 0 j g k
  return sames.flatten ++ (← apart es (i+1) j other.mvarId k)

/-- Leaves arithmetic of `AddsAtMost tys f n → AddsAtMost tys g m`, for a call from the state `a` to the state `b`. -/
elab "owes_step" a:ident b:ident old:ident : tactic => withMainContext do
  let av ← getFVarId a; let bv ← getFVarId b; let ov ← getFVarId old
  let (``AddsAtMost,#[tys,f,n]) := (← instantiateMVars (← ov.getType)).getAppFnArgs | throwError "a debt of all users expected"
  let (``AddsAtMost,#[_,g,m]) := (← instantiateMVars (← getMainTarget)).getAppFnArgs | throwError "a debt of all users expected"
  let f ← written f; let g ← written g
  let goal ← (← getMainGoal).replaceTargetDefEq (mkAppN (.const ``AddsAtMost []) #[tys,g,m])
  let goal ← goal.replaceLocalDeclDefEq ov (mkAppN (.const ``AddsAtMost []) #[tys,f,n])
  let gs ← goal.withContext do
    apart (← touched bv) 0 1 goal fun es g => g.withContext do
      let total ← Term.exprToSyntax (← growth av bv tys f)
      let ks ← es.mapM fun e => do let e ← Term.exprToSyntax e; `([$e])
      evalTacticAt (← `(tactic| refine AddsAtMost.step $old [$ks,*] (by simp_all) (by simp [keysFit,Ty.has,Ty.bound]; try simp_all) $total ?_ ?_)) g
  replaceMainGoal gs

/-- Proves for the contract that no call raises what it owes all users together by more than its requests bring in. `known` is what it knows
of its tokens, as for `covers_law`. -/
elab "owes_law" : tactic => withGoals <| withMainContext do
  let id := mkIdent (← stepOf (← instantiateMVars (← getMainTarget)))
  let known := mkIdent `known; let a := mkIdent `a; let b := mkIdent `b; let paid := mkIdent `paid; let other := mkIdent `apart
  let old := mkIdent `old; let own := mkIdent `own; let stranger := mkIdent `stranger
  evalTactic (← `(tactic| rintro $a:ident c m xs $b:ident $(mkIdent `valid):ident _ $(mkIdent `step):ident ⟨⟨_,_,_,_,_,_⟩,$own:ident,$stranger:ident,$(mkIdent `windows):ident⟩ $known:ident))
  liftMetaTactic1 fun g => g.withContext do
    let known ← getLocalDeclFromUserName `known
    let g ← g.replaceLocalDeclDefEq known.fvarId (← Core.betaReduce (← instantiateMVars known.type))
    g.replaceTargetDefEq (← Core.betaReduce (← instantiateMVars (← g.getType)))
  evalTactic (← `(tactic| (have $other := $known; open_step $(mkIdent `valid) of $id; note_different; note_apart $other; each_step $(mkIdent `step))))
  let mut says := #[]
  let mut told := []
  for way in ← getGoals do
    let name := match ← way.getTag with | .str _ m => m | _ => "a call"
    let ok ← closes way (← `(tactic| (
      close_windows
      refine ⟨?_,?_,?_⟩
      · write_out $b; exact $known
      · keep_only $other
        simp [plain_name, Spec.Request.to, Spec.Request.method, Spec.Request.Named, $other:ident]
      · intro n m $paid $old
        subst $own
        simp [Spec.Ledger, Spec.Request.to, Spec.Request.method, Spec.Request.args, plain_name, $other:ident, Spec.earned, Spec.Reply.confirms,
          $stranger:ident, gets_if, pays_if, stays, -Int.natCast_ediv] at $paid:ident
        owes_step $a $b $old
        · rintro k fit no
          match k, fit with
          | [x], _ =>
            try simp only [List.mem_cons,List.cons.injEq,and_true,List.not_mem_nil,or_false,not_or] at no
            try simp only [List.headD_cons]
            write_out $b
            try simp only [no,ite_false]
            by_numbers
        · intro F R had gets
          simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.headD_cons,Nat.add_zero] at had gets ⊢
          revert gets
          write_out $b
          intro gets
          try simp only [ite_true] at gets ⊢
          open_ways
          all_goals by_numbers)))
    if ok || told.contains name then continue
    told := name :: told
    says := says.push m!"{name}: could not show that it brings in what it adds to the debts"
  unless says.isEmpty do throwError "not shown\n{failed says}"
  setGoals []

/-- The source of the contract `i` of the common history `h`. -/
def specAt (h i : Lean.Expr) : MetaM Name := do
  let (``Spec.Together,args) := (← whnfR (← inferType h)).getAppFnArgs | throwError "a common history expected"
  let e := mkApp args[2]! i
  let e ← whnfCore ((← unfoldDefinition? e).getD e)
  let .const (.str root "spec") _ := e.getAppFn | throwError "{i} is no contract of `hence_import`"
  return root

/-- A debt as `x / d` with a fixed `d`: the proof keeps `x`, since only the last division may round. A stake and its reward in one
token are a sum `y + x / d`, and that is `(y * d + x) / d`. With it comes the proof that `d` times the debt is at most what is kept. -/
private partial def exact (e : Lean.Expr) : MetaM (Lean.Expr × Nat × Term) := do
  let whole : MetaM (Lean.Expr × Nat × Term) := return (e,1,← `(Nat.le_of_eq (Nat.mul_one _)))
  match e.getAppFnArgs with
  | (``HDiv.hDiv,#[_,_,_,_,x,d]) =>
    let some (d+1) ← (Meta.evalNat d).run | whole
    return (x,d+1,← `(Nat.div_mul_le_self _ _))
  | (``HAdd.hAdd,#[_,_,_,_,x,y]) =>
    let (x,m,p) ← exact x; let (y,n,q) ← exact y
    let d := max m n
    if d = 1 || (m != d && m != 1) || (n != d && n != 1) then return ← whole
    let finer (x : Lean.Expr) (m : Nat) (p : Term) : MetaM (Lean.Expr × Term) := do
      if m = d then return (x,p) else return (← mkAppM ``HMul.hMul #[x,mkNatLit d],← `(Nat.le_refl _))
    let (x,p) ← finer x m p; let (y,q) ← finer y n q
    return (← mkAppM ``HAdd.hAdd #[x,y],d,← `(Nat.le_trans (Nat.le_of_eq (Nat.add_mul _ _ _)) (Nat.add_le_add $p $q)))
  | _ => whole

/-- Proves that the parts of all users are at most the whole, from the `sum` invariants in the context. -/
elab "parts_law" : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail || !(← instantiateMVars d.type).isAppOf ``Adds then continue
    let h ← Term.exprToSyntax d.toExpr
    let saved ← saveState
    try
      evalTactic (← `(tactic| first
        | exact (AddsAtMost.parts $h _ _).more (by by_numbers)
        | exact (AddsAtMost.parts' $h _ _).more (by by_numbers)))
      return
    catch _ => saved.restore
  throwError "no `sum` invariant adds up what the users have"

/-- Proves `h.solvent i j owed`. The premises say which field of `i` holds the token `j`. What the contract owes one user becomes the
invariant: for every finite group of users, their debts without the last rounding are at most the balance. -/
elab "solvent_law" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  let (``Spec.Together.solvent,args) := goal.getAppFnArgs | throwError "`h.solvent i j owed` expected"
  let #[h,i,j,_,owed] := args[args.size-5:].toArray | throwError "`h.solvent i j owed` expected"
  let pool ← specAt h i; let coin ← specAt h j
  -- What the premises say of the contract at its creation is what it knows of its tokens.
  let start ← mkAppM ``Spec.Life.start #[← mkAppM ``Spec.Together.life #[h,i]]
  let token ← mkAppM ``Spec.Life.me #[← mkAppM ``Spec.Together.life #[h,j]]
  let mut known := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    unless (t.isAppOf ``Eq || t.isAppOf ``Ne || t.isAppOf ``Not) && (← isProp t) do continue
    let t ← withTransparency .instances <| kabstract t start
    unless t.hasLooseBVars do continue
    let t := Lean.Expr.lam `a (← inferType start) t .default
    -- The address of the token becomes a variable of the statement about one call.
    let t ← withTransparency .instances <| kabstract t token
    known := known.push (t,d.toExpr)
  if known.isEmpty then throwError "not proved. Which token does the contract mean? Give a premise such as `(own : h.pool.start.coin = h.coin.me)`"
  let S := (← inferType start)
  let facts := known.map (·.1)
  let J ← withLocalDeclD `coin (.const ``Nat []) fun coin => withLocalDeclD `a S fun a => do
    let facts := facts.map fun t => (t.instantiate1 coin).beta #[a]
    mkLambdaFVars #[coin,a] (facts.pop.foldr (fun p q => mkApp2 (.const ``And []) p q) facts.back!)
  let J ← Term.exprToSyntax J
  let proofs ← known.mapM fun k => Term.exprToSyntax k.2
  let proof ← match proofs with | #[one] => pure one | _ => `(⟨$proofs,*⟩)
  let limits := (getStructureInfo? (← getEnv) (coin ++ `State)).map (·.fieldNames) |>.getD #[]
  let mut pairs := #[]
  for x in limits do
    if ← forallTelescope (← inferType (.const (coin ++ `State ++ x) [])) fun xs r => return xs.size == 3 && r.isConstOf ``Nat then pairs := pairs.push x
  let s := mkIdent `s; let k := mkIdent `k; let x := mkIdent `x
  let free ← pairs.mapM fun p => `($(mkIdent (coin ++ `State ++ p)) $s $k $x = 0)
  let free ← if free.isEmpty then `(True) else free.pop.foldrM (fun p q => `($p ∧ $q)) free.back!
  let safe ← `(fun ($s : $(mkIdent (coin ++ `State))) ($k : Nat) => ∀ $x : Nat, $free)
  -- The field itself: the proofs below know nothing of the class.
  let holds ← whnf (← Term.elabTermAndSynthesize (← `(Spec.HasBalances.balance (p := $(mkIdent (coin ++ `spec))))) none)
  let holds ← Term.exprToSyntax holds
  let used ← `(["transfer","transferFrom","balanceOf","allowance","totalSupply"])
  let coinSpec := mkIdent (coin ++ `spec); let poolSpec := mkIdent (pool ++ `spec)
  let hs ← Term.exprToSyntax h; let is ← Term.exprToSyntax i; let js ← Term.exprToSyntax j
  let part (says : String) (t : TSyntax `term) (by_ : TSyntax `tactic) : TacticM (TSyntax `term) := do
    let t ← instantiateMVars (← Term.elabTermAndSynthesize t (some (.sort 0)))
    let g ← mkFreshExprSyntheticOpaqueMVar t
    -- These two name each call that they could not do.
    try let rest ← Tactic.run g.mvarId! (evalTactic by_); unless rest.isEmpty do throwError ""
    catch e => throwError "not proved. Tried: for every finite group of users, what the contract owes them is at most its balance\n{says}{e.toMessageData}"
    Term.exprToSyntax (← instantiateMVars g)
  let guards ← part "the token: " (← `(Guards $coinSpec $holds $safe $used)) (← `(tactic| guards_law))
  let allowed ← part "the token lets somebody take from the contract from the start: " (← `(∀ (l : Spec.Life $coinSpec) (k : Nat), $safe l.start k))
    (← `(tactic| (intro l k x; have s := l.created; cases s with | create s => open_step s of $(mkIdent coin); simp [*])))
  -- The debt of one user, as an exact number.
  let debt := (← whnfR owed)
  let (f,d,round) ← withLocalDeclD `s S fun s => withLocalDeclD `ks (mkApp (.const ``List [0]) (.const ``Nat [])) fun ks => do
    let who ← mkAppM ``List.headD #[ks,mkNatLit 0]
    let (x,d,round) ← exact (← written (mkApp2 debt s who).headBeta)
    return (← mkLambdaFVars #[s,ks] x,d,round)
  -- A part of a whole, such as `shares * assets / supply`: the whole is one number, and each field of the contract that is at least as much is tried.
  let shared ← lambdaTelescope f fun _ x => return x.isAppOf ``HDiv.hDiv
  let f ← Term.exprToSyntax f; let d := quote d
  if shared then
    let some info := getStructureInfo? (← getEnv) (pool ++ `State) | throwError "a contract of `hence_import` expected"
    for x in info.fieldNames do
      unless ← forallTelescope (← inferType (.const (pool ++ `State ++ x) [])) fun xs r => return xs.size == 1 && r.isConstOf ``Nat do continue
      let whole := mkIdent (pool ++ `State ++ x)
      let try_ (t : TSyntax `term) (by_ : TSyntax `tactic) : TacticM (Option (TSyntax `term)) := do
        let g ← mkFreshExprSyntheticOpaqueMVar (← instantiateMVars (← Term.elabTermAndSynthesize t (some (.sort 0))))
        if ← closes g.mvarId! by_ then return some (← Term.exprToSyntax (← instantiateMVars g)) else return none
      let some enough ← try_ (← `(∀ a, $(mkIdent (pool ++ `Valid)) a → AddsAtMost [.address] ($f a) ($whole a)))
        (← `(tactic| (intro a valid; open_step valid of $(mkIdent pool); parts_law))) | continue
      let first ← part "the contract owes something from the start: " (← `(∀ (l : Spec.Life $poolSpec), $whole l.start = 0))
        (← `(tactic| (intro l; have s := l.created; cases s with | create s => open_step s of $(mkIdent pool); simp [*])))
      let step ← part "" (← `(∀ (me coin : Nat), ∀ a c m xs b, $(mkIdent (pool ++ `Valid)) a → $(mkIdent (pool ++ `Valid)) b → $(mkIdent (pool ++ `Step)) a c m xs b →
          Called me c xs → $J coin a → $J coin b ∧ (∀ x ∈ xs, x.request.to = some coin → x.request.method ∈ $used ∧ x.request.Named) ∧
          ∀ n m : Nat, Ledger me coin (xs.map fun x => (x.request,x.reply)) n m → (($whole a : Nat) : Int) ≤ n → (($whole b : Nat) : Int) ≤ m))
        (← `(tactic| (intro me coin; covers_law)))
      evalTactic (← `(tactic| exact (($enough _ (Spec.Life.valid (Spec.Together.life $hs $is))).more (Int.ofNat_le.mp (Spec.Together.covered $hs (i := $is) (j := $js) (by decide)
        $guards (J := $J _) (owes := fun a => (($whole a : Nat) : Int)) ($step _ _) ($allowed _ _) $proof
        (by show (($whole _ : Nat) : Int) ≤ _; rw [$first:term]; exact Int.natCast_nonneg _)))).solvent' (fun _ => Nat.le_refl _)))
      return
    throwError "not proved. No field of the contract is always as much as all users have together"
  let first ← part "the contract owes something from the start: " (← `(∀ (l : Spec.Life $poolSpec) (k : List Nat), $f l.start k = 0))
    (← `(tactic| (intro l k; have s := l.created; cases s with | create s => open_step s of $(mkIdent pool); simp [*])))
  let step ← part "" (← `(∀ (me coin : Nat), ∀ a c m xs b, $(mkIdent (pool ++ `Valid)) a → $(mkIdent (pool ++ `Valid)) b → $(mkIdent (pool ++ `Step)) a c m xs b →
      Called me c xs → $J coin a → $J coin b ∧ (∀ x ∈ xs, x.request.to = some coin → x.request.method ∈ $used ∧ x.request.Named) ∧
      ∀ n m : Nat, Ledger me coin (xs.map fun x => (x.request,x.reply)) n m → AddsAtMost [.address] ($f a) ($d * n) → AddsAtMost [.address] ($f b) ($d * m)))
    (← `(tactic| (intro me coin; owes_law)))
  evalTactic (← `(tactic| exact (Spec.Together.backed $hs (i := $is) (j := $js) (by decide) $guards (J := $J _)
    (Backed := fun a n => AddsAtMost [.address] ($f a) ($d * n)) (fun _ _ _ le b => b.more (Nat.mul_le_mul_left _ le)) ($step _ _) ($allowed _ _)
    $proof (.zero fun k _ => $first _ k)).solvent (by decide) (fun _ => $round)))

/-- What a proof keeps through the history of several contracts, read from the finished proof. The statement does not say it, and it tells an
auditor why the statement is true. -/
def keeps (proof : Lean.Expr) : MetaM (List String) := do
  let found ← IO.mkRef (#[] : Array String)
  let name (e : Lean.Expr) : String := match e.getAppFn with | .const (.str _ x) _ => x | _ => "the contract"
  let show_ (i j : Lean.Expr) (says : String) : IO Unit := do
    let text := s!"{says}. Here s is the state of {name i}, and balance is what it has at {name j}"
    found.modify fun xs => if xs.contains text then xs else xs.push text
  let flat (e : Lean.Expr) : MetaM String := return " ".intercalate ((toString (← ppExpr e)).split Char.isWhitespace |>.toList.map (·.toString) |>.filter (· ≠ ""))
  proof.forEach fun e => do
    let covered := e.isAppOf ``Spec.Together.covered
    unless covered || e.isAppOf ``Spec.Together.backed do return
    let some info := (← getEnv).find? e.getAppFn.constName! | return
    let names ← forallTelescope info.type fun xs _ => xs.mapM fun x => return (← x.fvarId!.getUserName)
    let args := e.getAppArgs
    let arg (n : Name) : Option Lean.Expr := (names.idxOf? n).bind (args[·]?)
    let (some i,some j) := (arg `i,arg `j) | return
    if covered then
      let some (.lam _ t b _) := arg `owes | return
      if t.hasLooseBVars then return
      withLocalDeclD `s t fun s => do
        let b := (b.instantiate1 s).headBeta
        let b := if b.isAppOf ``Nat.cast || b.isAppOf ``Int.ofNat then b.appArg! else b
        show_ i j s!"{← flat b} is at most balance"
    else
      let some (.lam _ t (.lam _ _ b _) _) := arg `Backed | return
      if t.hasLooseBVars then return
      withLocalDeclD `s t fun s => withLocalDeclD `balance (.const ``Nat []) fun n => do
        let (``AddsAtMost,#[_,f,most]) := (b.instantiateRev #[s,n]).headBeta.getAppFnArgs | return
        withLocalDeclD `ks (mkApp (.const ``List [0]) (.const ``Nat [])) fun ks => withLocalDeclD `who (.const ``Nat []) fun who => do
          let debt := (f.beta #[ks]).headBeta.replace fun e => if e.isAppOf ``List.headD && e.getAppArgs[1]? == some ks then some who else none
          show_ i j s!"{← flat debt}, added up over any finite group of users who, is at most {← flat most}"
  return (← found.get).toList

end Hence.Core.Theory
