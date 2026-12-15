import FormalEVM.IR.Auto.Batch.AccountTransfers
import FormalEVM.IR.Auto.InferUpdates

/-! Runtime certificates for Fixed endpoints that update a local supply
and the sender's balance, or move units to a second address. Symbolic slots
avoid hashing, enumeration, and a distinctness assumption. Replay checks
the whole balance function even at keys omitted from the compiler hints. -/
namespace FormalEVM.IR.Auto.Batch.Accounts
open EVM DSL.Fixed FrameProof
set_option maxHeartbeats 900000

variable {σ : Type} {cols : Columns σ} {a b : σ} {s t : Storage.State}
    {journal : List Storage.Log} {c : Bytes} {p : Bucket.Plan} {rows : List FixedEntry.Row}
    {labels tags reads writes : List Nat} {ts : List WP.Trace} {ds : List (Endpoint σ)}

structure Change (cols : Columns σ) (owner : Nat) (a b : σ) (s t : Storage.State)
    (journal : List Storage.Log := []) : Prop where
  logs : t.logs = s.logs ++ journal
  current : t.current = assign (assign s.current 1 (cols.total b))
    (LP.units owner) (cols.balance b owner)
  others : cols.balance b = assign (cols.balance a) owner (cols.balance b owner)
  fits : cols.total b < modulus
  width : cols.balance b owner < modulus

theorem Change.ready {k : Nat} (ok : Change cols k a b s t journal) (rep : Ready cols a s) :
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

def Mutation (cols : Columns σ) (owner : Nat) (dst : Option Nat) (a b : σ) (s t : Storage.State)
    (journal : List Storage.Log := []) :=
  match dst with
  | none => Change cols owner a b s t journal
  | some to => Transfer cols owner to a b s t journal

theorem Mutation.ready {owner : Nat} {dst : Option Nat}
    (ok : Mutation cols owner dst a b s t journal) (rep : Ready cols a s) : Ready cols b t := by
  cases dst
  · exact Change.ready ok rep
  · exact Transfer.ready ok rep

def recipient (h : Header) (xs : List Nat) :=
  if h.layout = [.address,.uint] then xs.head? else none

def applied (cols : Columns σ) (h : Header) (owner self : Nat) (dst : Option Nat) (a : σ) (s t : Storage.State) :
    DSL.Fixed.Flow (DSL.Fixed.Result σ) → Prop
  | .done r => r.values = (if WidthGuard.acknowledges h then [1] else []) ∧ r.logs.all (Eventful.legal cols.events) = true ∧
      Mutation cols owner dst a r.state s t (r.logs.map (Eventful.encodeLog self))
  | _ => False

def after (cols : Columns σ) : PostFor σ :=
  fun d a ctx i s rev t =>
    let out := d.admit a ctx (Surface.params d.header i)
    if rev then t = s ∧ out = .fail else applied cols d.header ctx.sender ctx.self (recipient d.header (Surface.params d.header i)) a s t out

/-- Generalize recursive byte reads before branching on checked arithmetic. -/
theorem words {d : Endpoint σ} {ctx : Context} {i : Input} {e : Storage.Env} {time : Nat}
    {flow : FrameProof.Flow}
    (valid : WidthGuard.accepted d.header i = true)
    (step : ∀ w : Nat → Nat, (∀ k, w k < 2^256) → d.header.accepts (arguments d.header w) = true →
      flow.eval w i e time s (fun rev t =>
        let out := d.admit a ctx (arguments d.header w)
        if rev then t = s ∧ out = .fail else applied cols d.header ctx.sender ctx.self (recipient d.header (arguments d.header w)) a s t out) [] s) :
    flow.eval (WP.words i) i e time s (after cols d a ctx i s) [] s :=
  step (WP.words i) (fun _ => WidthGuard.uint _) valid

theorem expandChange {k : Nat} :
    Change cols k a b s t journal ↔
    t.logs = s.logs ++ journal ∧ t.current = assign (assign s.current 1 (cols.total b))
      (LP.units k) (cols.balance b k) ∧
    cols.balance b = assign (cols.balance a) k (cols.balance b k) ∧
    cols.total b < modulus ∧ cols.balance b k < modulus :=
  ⟨fun h => ⟨h.logs,h.current,h.others,h.fits,h.width⟩,
   fun ⟨l,c,o,f,w⟩ => ⟨l,c,o,f,w⟩⟩

def Runtime (cols : Columns σ) (c : Bytes) (ds : List (Endpoint σ))
    (pre : σ → Storage.State → Prop := Ready cols) : Prop :=
  ∃ p rows, FixedEntry.Checked c p (ds.map Endpoint.header) rows ∧
    ∀ d ∈ ds, if d.header.view then Surface.View c p d (Ready cols)
      else WidthGuard.LinkedHeader c p pre (after cols) d

/-- Keep the scalar compilation pipeline independent of indexed layouts.
The two filters cover precisely the original, ordered ABI. -/
theorem assemble {pre : σ → Storage.State → Prop} {actions : List WidthGuard.Trace}
    (ok : FixedEntry.Checked c p (ds.map Endpoint.header) rows)
    (scan : jumpdests c = labels) (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (readers : pick ds reads = ds.filter fun d => d.header.view)
    (writers : pick ds writes = ds.filter fun d => !d.header.view)
    (same : ((pick ds reads).map propose).map (endpoint cols) = pick ds reads)
    (paths : Surface.check c p labels (((pick ds reads).map propose).map (field cols))
      (pick tags reads) ts = true)
    (trace : Surface.semantics (((pick ds reads).map propose).map (field cols)) ts)
    (length : (pick ds writes).length = writes.length)
    (code : verifyHeaders WidthGuard.checkHeader c p labels (pick ds writes) (pick tags writes) actions = true)
    (replay : obligations (WidthGuard.Implements pre (after cols)) (pick ds writes) actions) :
    Runtime cols c ds pre := by
  have read : ∀ d ∈ ((pick ds reads).map propose).map (endpoint cols),
      Surface.View c p d (Ready cols) := by
    apply views ok scan paths trace
    · rw [same]; exact List.map_subset _ (pick_subset ds)
    · change ((pick ds reads).map propose).map ((fun d => FixedEntry.tag d.header) ∘ endpoint cols) = _
      rw [← List.map_map,same,← wire,pick_map]
  have write := FrameProof.certifyHeaders WidthGuard.checkHeader (Q := WidthGuard.LinkedHeader c p pre (after cols))
    ok scan wire length code replay (fun e m s h b a => WidthGuard.linkHeader e m s h b a)
  rw [same,readers] at read
  rw [writers] at write
  refine ⟨_,_,ok,?_⟩
  intro d mem
  split
  next h => exact read _ (List.mem_filter.mpr ⟨mem,h⟩)
  next h => exact write.2 _ (List.mem_filter.mpr ⟨mem,by simpa using h⟩)

theorem liftedFailure {α β : Type} (x : Option α) :
    DSL.Fixed.Flow.bind (liftM x) (fun _ => (.fail : DSL.Fixed.Flow β)) = .fail := by
  cases x <;> rfl

theorem safeCredit {x n : Nat} (ok : x + n < 2^256) :
    DSL.Checked.add x n = some (x + n) :=
  ite_eq_left ok

theorem safeDebit {x n : Nat} (ok : n ≤ x) :
    DSL.Checked.sub x n = some (x - n) :=
  ite_eq_left ok

theorem exactDebit {x n : Nat} (fit : x < modulus) (ok : n ≤ x) :
    (x + modulus - n) % modulus = x - n :=
  Checked.Plain.sub_word fit ok

theorem deniedDebit {x n : Nat} (short : x < n) :
    DSL.Checked.sub x n = none :=
  ite_eq_right (Nat.not_le_of_lt short)

/-- Once all checked binds succeeded, account for the full journal before
solving the storage equations. Missing or forged logs leave an open goal. -/
macro "check_account_events" : tactic => `(tactic|
  (try simp only [List.all_nil, true_and]
   try
     refine ⟨?_, ?_, ?_⟩
     · simp only [List.all_cons, List.all_nil, Eventful.legal, Log.valid, Bool.and_eq_true]
       finish_events
     · simp only [List.map_cons, List.map_nil, Eventful.encodeLog, *]
       rfl))

macro "replay_account_paths " columns:ident "[" rules:ident,* "]" : tactic => `(tactic|
  (repeat
    apply addWrite
    · constructor
      · check_widths [ackAction]
      intro j f a s ready valid
      have senderWidth := f.sender.isLt
      have key := LP.unitKey senderWidth
      apply Accounts.words valid
      intro w bound accepted
      simp [action,ackAction,Header.accepts,Header.layout,Field.layout,
        arguments,DSL.Fixed.accepts,Atom.accepts,List.range_succ] at accepted
      simp only [Nat.reducePow] at bound
      try
        change Funded $columns:ident a s at ready
        obtain ⟨ready, issued⟩ := ready
        have apart : LP.units f.sender.val ≠ 1 := by unfold LP.units; omega
        have senderBound : ($columns:ident).balance a f.sender.val ≤ ($columns:ident).total a :=
          issued.1.bound f.sender.val
        have creditFits := Sum.credit issued ready.fits senderWidth
        simp only [$columns:ident] at senderBound creditFits
      obtain ⟨total, funds, fits, widths⟩ := ready
      simp only [$columns:ident] at total funds fits widths
      have senderFunds := funds _ senderWidth
      have senderFits := widths _ senderWidth
      try
        have dest : w 4 < 2^160 := accepted.1
        have destKey := LP.unitKey dest
        have destFunds := funds _ dest
        have destFits := widths _ dest
      normalize_events [ackAction, WidthGuard.acknowledges, Field.decode, Atom.decode, List.range_succ,
        Arithmetic.eval, DSL.Checked.Bin.eval, Normalize.liftNone, Normalize.liftSome,
        arguments, applied, recipient, Mutation, expandChange, Transfer, sameKey,
        transferUnits, Normalize.liftBind, liftedFailure, assign, $columns:ident, $[$rules:ident],*]
      all_goals
        intros
        first
        | rfl
        | constructor
          · intro passed
            have paid := safeDebit (Nat.le_of_not_lt passed)
            simp (disch := omega) only [safeDebit, exactDebit, Normalize.liftSome,
              DSL.Fixed.Flow.bind, ite_true, true_and]
            first
            | have enough := creditFits (w 4) _ _ paid
              erw [safeCredit enough]
              simp only [Nat.mod_eq_of_lt enough, Normalize.liftSome,
                DSL.Fixed.Flow.bind, true_and]
              check_account_events
              exact ⟨_, _, rfl, rfl, Nat.lt_of_le_of_lt (Nat.sub_le _ _) senderFits, enough⟩
            | simp only [modulus]
              check_account_events
              exact ⟨rfl, by omega, by omega⟩
          · intro short
            simp only [deniedDebit short, Normalize.liftNone, DSL.Fixed.Flow.bind, liftedFailure]
        | rename_i z ok fit
          simp only [DSL.Checked.add, DSL.Checked.sub] at ok
          split at ok <;> simp at ok
          simp (disch := omega) only [safeCredit, safeDebit, Nat.mod_eq_of_lt,
            exactDebit, Normalize.liftSome, DSL.Fixed.Flow.bind, ite_true, true_and]
          simp only [modulus] at fit ⊢
          check_account_events
          exact ⟨rfl, by omega, by omega⟩
        | refine ⟨by split <;> assumption, ?_, ?_⟩
          · intro no
            erw [no]
            rfl
          · intro y ok fit
            erw [ok]
            simp only [Normalize.liftSome, DSL.Fixed.Flow.bind, true_and]
            check_account_events
            exact ⟨_, y, rfl, rfl, by assumption, fit⟩
        | finish_events
   exact True.intro))

open Lean Meta Elab Inference

open Tactic in
elab "replay_accounts " columns:ident : tactic => withMainContext do
  let cols ← elabTerm columns none
  let rules ← Update.eventRules (← mkAppM ``Columns.events #[cols])
  evalTactic (← `(tactic| replay_account_paths $columns [$[$rules:ident],*]))

/-- Infer two logical slots on the shared symbols of the original Fixed API.
The first success condition only concerns the sender, so no other balance
can be inferred or trusted here. Replay checks the entire function. -/
private def plan (cols state ctx d : Expr) : MetaM Expr := do
  let fields ← elements d.appFn!.appArg!
  -- The ABI proposes a move. Independent replay below must match the
  -- whole source body and the two complete storage maps on every path.
  let move ← isDefEq d.appFn!.appArg! (← mkListLit (mkConst ``Field)
      [mkApp (mkConst ``Field.scalar) (mkConst ``Atom.address),
       mkApp (mkConst ``Field.scalar) (mkConst ``Atom.uint)])
  unless move do
    for f in fields do
      let field ← whnf f
      unless field.isAppOf ``Field.scalar && (← whnf field.appArg!).isConstOf ``Atom.uint do
        throwError "expected uint256 inputs or a transfer to (address, uint256)"
  let decls := fields.map fun _ => (`arg,fun _ => pure (mkConst ``Nat))
  withLocalDeclsD decls fun args => do
    let sender := mkApp (mkConst ``Context.sender) ctx
    let total ← mkAppM ``Columns.total #[cols,state]
    let funds ← mkAppM ``Columns.balance #[cols,state,sender]
    let call := mkAppN d.appArg! (#[state,ctx] ++ args)
    if move then
      let bind := (← zetaReduce call.headBeta).headBeta.consumeMData
      unless bind.isAppOf ``Bind.bind do throwError "expected a checked move"
      return ← withLocalDeclD `moved (← mkArrow (mkConst ``Nat) (mkConst ``Nat)) fun moved => do
        let encode ← mkLambdaFVars #[state] (toExpr ([] : List Nat))
        Update.lowerContinuation ctx encode d (mkApp bind.appArg! moved) args #[] (allowEmpty := true)
    Update.withPrefix ctx args #[total,funds] call fun temps tests body => do
      let result ← whnf body
      unless result.isAppOf ``DSL.Fixed.Flow.done do
        throwError "expected a local account update, got {body}"
      unless (← elements (← mkAppM ``DSL.Fixed.Result.values #[result.appArg!])).isEmpty do
        throwError "expected an update without explicit return values"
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
        toExpr writes.toList, ← Update.emissions ctx args result.appArg!]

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
      if d.isAppOfArity ``action 4 || d.isAppOfArity ``ackAction 4 then
        plans := plans.push (← plan cols state ctx d)
    mkListLit (mkConst ``Update.Plan) plans.toList

end FormalEVM.IR.Auto.Batch.Accounts
