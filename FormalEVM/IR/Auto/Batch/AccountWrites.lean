import FormalEVM.IR.Auto.Batch.Accounts
import FormalEVM.IR.Auto.UpdateReplay
import FormalEVM.IR.Auto.InferUpdates

/-! Runtime certificates for Fixed endpoints that update a local supply
and the sender's balance. Symbolic slots avoid hashing, enumeration, and a
distinctness assumption. The projection used by inference is only a hint:
replay must also check the balance function away from the selected key. -/
namespace FormalEVM.IR.Auto.Batch.Accounts
open EVM DSL.Fixed FrameProof
set_option maxHeartbeats 900000

variable {σ : Type} {cols : Columns σ} {a b : σ} {s t : Storage.State}
    {c : Bytes} {p : Bucket.Plan} {rows : List FixedEntry.Row}
    {labels tags reads writes : List Nat} {ts : List WP.Trace} {ds : List (Endpoint σ)}

structure Change (cols : Columns σ) (owner : Nat) (a b : σ) (s t : Storage.State) : Prop where
  logs : t.logs = s.logs
  current : t.current = assign (assign s.current 1 (cols.total b))
    (LP.units owner) (cols.balance b owner)
  others : cols.balance b = assign (cols.balance a) owner (cols.balance b owner)
  fits : cols.total b < modulus
  width : cols.balance b owner < modulus

theorem Change.ready {k : Nat} (ok : Change cols k a b s t) (rep : Ready cols a s) :
    Ready cols b t := by
  refine ⟨?_,?_,ok.fits,?_⟩
  · rw [ok.current]; simp [assign,LP.units]; omega
  · intro x hx
    rw [ok.current]
    by_cases eq : x = k
    · simp [assign,eq]
    · have ne : LP.units x ≠ LP.units k := by simpa [LP.units]
      have n1 : LP.units x ≠ 1 := by unfold LP.units; omega
      simp only [assign,ite_eq_right ne,ite_eq_right n1,rep.funds _ hx]
      exact (congrFun ok.others x).trans (ite_eq_right eq) |>.symm
  · intro x hx
    by_cases eq : x = k
    · exact eq.symm ▸ ok.width
    rw [congrFun ok.others x]
    simpa [assign,eq] using rep.widths x hx

def applied (cols : Columns σ) (owner : Nat) (a : σ) (s t : Storage.State) :
    DSL.Fixed.Flow (DSL.Fixed.Result σ) → Prop
  | .done r => r.values = [] ∧ r.logs = [] ∧ Change cols owner a r.state s t
  | _ => False

def after (cols : Columns σ) : PostFor σ :=
  fun d a ctx i s rev t =>
    let out := d.admit a ctx (Surface.params d.header i)
    if rev then t = s ∧ out = .fail else applied cols ctx.sender a s t out

/-- Generalize recursive byte reads before branching on checked arithmetic. -/
theorem words {d : Endpoint σ} {ctx : Context} {i : Input} {e : Storage.Env} {time : Nat}
    {flow : FrameProof.Flow}
    (step : ∀ w : Nat → Nat, (∀ k, w k < 2^256) →
      flow.eval w i e time s (fun rev t =>
        let out := d.admit a ctx (arguments d.header w)
        if rev then t = s ∧ out = .fail else applied cols ctx.sender a s t out) [] s) :
    flow.eval (WP.words i) i e time s (after cols d a ctx i s) [] s :=
  step (WP.words i) (fun _ => WidthGuard.uint _)

theorem expandChange {k : Nat} :
    Change cols k a b s t ↔
    t.logs = s.logs ∧ t.current = assign (assign s.current 1 (cols.total b))
      (LP.units k) (cols.balance b k) ∧
    cols.balance b = assign (cols.balance a) k (cols.balance b k) ∧
    cols.total b < modulus ∧ cols.balance b k < modulus :=
  ⟨fun h => ⟨h.logs,h.current,h.others,h.fits,h.width⟩,
   fun ⟨l,c,o,f,w⟩ => ⟨l,c,o,f,w⟩⟩

def Runtime (cols : Columns σ) (c : Bytes) (ds : List (Endpoint σ)) : Prop :=
  ∃ p rows, FixedEntry.Checked c p (ds.map Endpoint.header) rows ∧
    ∀ d ∈ ds, if d.header.view then Surface.View c p d (Ready cols)
      else LinkedPost c p (Ready cols) (after cols) d

/-- Keep the scalar compilation pipeline independent of indexed layouts.
The two filters cover precisely the original, ordered ABI. -/
theorem assemble {actions : List FrameProof.Flow}
    (ok : FixedEntry.Checked c p (ds.map Endpoint.header) rows)
    (scan : jumpdests c = labels) (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (readers : pick ds reads = ds.filter fun d => d.header.view)
    (writers : pick ds writes = ds.filter fun d => !d.header.view)
    (same : ((pick ds reads).map propose).map (endpoint cols) = pick ds reads)
    (paths : Surface.check c p labels (((pick ds reads).map propose).map (field cols))
      (pick tags reads) ts = true)
    (trace : Surface.semantics (((pick ds reads).map propose).map (field cols)) ts)
    (length : (pick ds writes).length = writes.length)
    (code : verify c p labels (pick ds writes) (pick tags writes) actions = true)
    (replay : obligations (ImplementsPost (Ready cols) (after cols)) (pick ds writes) actions) :
    Runtime cols c ds := by
  have read : ∀ d ∈ ((pick ds reads).map propose).map (endpoint cols),
      Surface.View c p d (Ready cols) := by
    apply views ok scan paths trace
    · rw [same]; exact List.map_subset _ (pick_subset ds)
    · change ((pick ds reads).map propose).map ((fun d => FixedEntry.tag d.header) ∘ endpoint cols) = _
      rw [← List.map_map,same,← wire,pick_map]
  have write := FrameProof.certify (Q := LinkedPost c p (Ready cols) (after cols))
    ok scan wire length code replay (fun e m s h b a => linkPost e m s h b a)
  rw [same,readers] at read
  rw [writers] at write
  refine ⟨_,_,ok,?_⟩
  intro d mem
  split
  next h => exact read _ (List.mem_filter.mpr ⟨mem,h⟩)
  next h => exact write.2 _ (List.mem_filter.mpr ⟨mem,by simpa using h⟩)

macro "replay_accounts " columns:ident : tactic => `(tactic|
  (repeat
    apply addWrite
    · intro j f a s ready
      have senderWidth := f.sender.isLt
      have key := LP.unitKey senderWidth
      apply Accounts.words
      intro w bound
      simp only [Nat.reducePow] at bound
      obtain ⟨total, funds, fits, widths⟩ := ready
      specialize funds _ senderWidth
      specialize widths _ senderWidth
      simp only [$columns:ident] at total funds fits widths
      normalize_events [Field.decode, Atom.decode, List.range_succ,
        Arithmetic.eval, DSL.Checked.Bin.eval, Normalize.liftNone, Normalize.liftSome,
        arguments, applied, expandChange, assign, $columns:ident]
      all_goals (intros; rfl)
   exact True.intro))

open Lean Meta Elab Inference

/-- Infer two logical slots on the shared symbols of the original Fixed API.
The first success condition only concerns the sender, so no other balance
can be inferred or trusted here. Replay checks the entire function. -/
private def plan (cols state ctx d : Expr) : MetaM Expr := do
  let fields ← elements d.appFn!.appArg!
  for f in fields do
    let field ← whnf f
    unless field.isAppOf ``Field.scalar && (← whnf field.appArg!).isConstOf ``Atom.uint do
      throwError "local account actions expect uint256 inputs"
  let decls := fields.map fun _ => (`arg,fun _ => pure (mkConst ``Nat))
  withLocalDeclsD decls fun args => do
    let sender := mkApp (mkConst ``Context.sender) ctx
    let total ← mkAppM ``Columns.total #[cols,state]
    let funds ← mkAppM ``Columns.balance #[cols,state,sender]
    let call := mkAppN d.appArg! (#[state,ctx] ++ args)
    Update.withPrefix ctx args #[total,funds] call fun temps tests body => do
      let result ← whnf body
      unless result.isAppOf ``DSL.Fixed.Flow.done do
        throwError "expected a local account update, got {body}"
      unless (← elements (← mkAppM ``DSL.Fixed.Result.values #[result.appArg!])).isEmpty &&
          (← elements (← mkAppM ``DSL.Fixed.Result.logs #[result.appArg!])).isEmpty do
        throwError "local account actions must not return values or emit events"
      let post ← mkAppM ``DSL.Fixed.Result.state #[result.appArg!]
      let supply ← whnf (← mkAppM ``Columns.total #[cols,post])
      let newBalance ← whnf (← mkAppM ``Columns.balance #[cols,post])
      let updated := (mkApp newBalance sender).headBeta.consumeMData
      unless updated.isAppOf ``ite do
        throwError "expected a conditional assignment to the sender's balance, got {updated}"
      let mut writes := #[]
      for value in #[supply, updated.appFn!.appArg!], k in [:2] do
        let some i ← temps.findIdxM? (isDefEq value) |
          throwError "expected checked assignments to the supply and sender's balance"
        writes := writes.push (k, Update.Source.temp i)
      mkAppM ``Update.Plan.mk #[← mkAppM ``Endpoint.header #[d], toExpr tests.toList,
        toExpr writes.toList, ← mkListLit (mkConst ``Update.Emission) []]

elab "infer_accounts " ds:term " using " column:term : term => do
  let cols ← Term.elabTerm column none
  let σ := (← inferType cols).appArg!
  let methods ← Term.elabTermEnsuringType ds (mkApp (mkConst ``List [.zero]) (mkApp (mkConst ``Endpoint) σ))
  Term.synthesizeSyntheticMVarsNoPostponing
  let methods ← elements (← instantiateMVars methods)
  withLocalDeclD `state σ fun state => withLocalDeclD `ctx (mkConst ``DSL.Fixed.Context) fun ctx => do
    let mut plans := #[]
    for method in methods do
      let d := method.consumeMData
      if d.isAppOfArity ``action 4 then
        plans := plans.push (← plan cols state ctx d)
    mkListLit (mkConst ``Update.Plan) plans.toList

end FormalEVM.IR.Auto.Batch.Accounts
