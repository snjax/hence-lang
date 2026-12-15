import FormalEVM.IR.Auto.Batch.PairRead
import FormalEVM.IR.Auto.InferUpdates

/-! Runtime certificates for Fixed endpoints that update a local supply
and the sender's balance, or move units to a second address. Symbolic slots
keep balance writes independent of the optional permission table. A grant
uses the LP pair layout and must match both complete mathematical functions. -/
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
  unchanged : cols.limits b = cols.limits a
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

/-- Full pair assignment. The caller and recipient are taken from the frame
and its decoded input, independently of the compiler's proposed storage plan. -/
def Grant (cols : Columns σ) (owner spender : Nat) (a b : σ) (s t : Storage.State) :=
  cols.total b = cols.total a ∧ cols.balance b = cols.balance a ∧
  t.current = assign s.current (LP.limit owner spender) (cols.limits b owner spender) ∧
  cols.limits b owner spender < modulus ∧
  cols.limits b = fun x y =>
    if x = owner ∧ y = spender then cols.limits b owner spender else cols.limits a x y

theorem Grant.ready {owner spender : Nat} (ok : Grant cols owner spender a b s t)
    (rep : Ready cols a s) : Ready cols b t := by
  obtain ⟨total,balance,current,_⟩ := ok
  have small : 1 ≠ LP.limit owner spender := Nat.ne_of_lt
    (Nat.lt_of_lt_of_le (by decide) (LP.limit_ge owner spender))
  refine ⟨?_,?_,total.symm ▸ rep.fits, by rw [balance]; exact rep.widths⟩
  · rw [current,total]; simp only [assign,ite_eq_right small,rep.shares]
  · intro k h
    rw [current,balance]
    simp only [assign,ite_eq_right (LP.distinct h owner spender),rep.funds _ h]

def Delegated (cols : Columns σ) (agent src dst : Nat) (a b : σ) (s t : Storage.State) :=
  src < 2^160 ∧ dst < 2^160 ∧ cols.limits b src agent < modulus ∧
  (cols.limits b = fun x y =>
    if x = src ∧ y = agent then cols.limits b src agent else cols.limits a x y) ∧
  Movement cols src dst a b {s with current := assign s.current (LP.limit src agent) (cols.limits b src agent)} t

theorem Delegated.ready {agent src dst : Nat} (ok : Delegated cols agent src dst a b s t)
    (rep : Ready cols a s) : Ready cols b t := by
  apply ok.2.2.2.2.ready
  have small : 1 ≠ LP.limit src agent := Nat.ne_of_lt
    (Nat.lt_of_lt_of_le (by decide) (LP.limit_ge src agent))
  refine ⟨?_,?_,rep.fits,rep.widths⟩
  · exact (ite_eq_right small).trans rep.shares
  · intro k h
    exact (ite_eq_right (LP.distinct h src agent)).trans (rep.funds _ h)

def Mutation (cols : Columns σ) (owner : Nat) (dst : Option Nat) (via : Option (Nat × Nat))
    (a b : σ) (s t : Storage.State) (journal : List Storage.Log := []) :=
  match via with
  | some (src,to) => t.logs = s.logs ++ journal ∧ Delegated cols owner src to a b s t
  | none => match dst with
    | none => Change cols owner a b s t journal
    | some to => t.logs = s.logs ++ journal ∧
        (Transfer cols owner to a b s t ∨ Grant cols owner to a b s t)

theorem Mutation.ready {owner : Nat} {dst : Option Nat} {via : Option (Nat × Nat)}
    (ok : Mutation cols owner dst via a b s t journal) (rep : Ready cols a s) : Ready cols b t := by
  rcases via with _ | ⟨src,to⟩
  · cases dst
    · exact Change.ready ok rep
    · exact ok.2.elim (fun h => Transfer.ready h rep) (fun h => Grant.ready h rep)
  · exact ok.2.ready rep

def spends (h : Header) := h.layout = [.address,.address,.uint]
instance (h : Header) : Decidable (spends h) := by unfold spends; infer_instance

def route (h : Header) (w : Nat → Nat) :=
  if spends h then some (w 4,w 36) else none

def PairAt (cols : Columns σ) (a : σ) (s : Storage.State) (x y : Nat) :=
  s.current (LP.limit x y) = cols.limits a x y ∧ cols.limits a x y < modulus

def premise (cols : Columns σ) (pre : σ → Storage.State → Prop) (d : Endpoint σ) :
    WidthGuard.InputPre σ :=
  fun f a s => pre a s ∧
    (spends d.header → PairAt cols a s (WP.words (World.Pure.input f) 4) f.sender.val)

def recipient (h : Header) (xs : List Nat) :=
  if h.layout = [.address,.uint] then xs.head? else none

def applied (cols : Columns σ) (h : Header) (owner self : Nat) (dst : Option Nat) (via : Option (Nat × Nat)) (a : σ) (s t : Storage.State) :
    DSL.Fixed.Flow (DSL.Fixed.Result σ) → Prop
  | .done r => r.values = (if WidthGuard.acknowledges h then [1] else []) ∧ r.logs.all (Eventful.legal cols.events) = true ∧
      Mutation cols owner dst via a r.state s t (r.logs.map (Eventful.encodeLog self))
  | _ => False

def after (cols : Columns σ) : PostFor σ :=
  fun d a ctx i s rev t =>
    let out := d.admit a ctx (Surface.params d.header i)
    if rev then t = s ∧ out = .fail else applied cols d.header ctx.sender ctx.self (recipient d.header (Surface.params d.header i)) (route d.header (WP.words i)) a s t out

/-- Generalize recursive byte reads before branching on checked arithmetic. -/
theorem words {d : Endpoint σ} {ctx : Context} {i : Input} {e : Storage.Env} {time : Nat}
    {flow : FrameProof.Flow}
    (valid : WidthGuard.accepted d.header i = true)
    (cell : spends d.header → PairAt cols a s (WP.words i 4) ctx.sender)
    (step : ∀ w : Nat → Nat, (∀ k, w k < 2^256) → d.header.accepts (arguments d.header w) = true →
      (spends d.header → PairAt cols a s (w 4) ctx.sender) →
      flow.eval w i e time s (fun rev t =>
        let out := d.admit a ctx (arguments d.header w)
        if rev then t = s ∧ out = .fail else applied cols d.header ctx.sender ctx.self (recipient d.header (arguments d.header w)) (route d.header w) a s t out) [] s) :
    flow.eval (WP.words i) i e time s (after cols d a ctx i s) [] s :=
  step (WP.words i) (fun _ => WidthGuard.uint _) valid cell

theorem expandChange {k : Nat} :
    Change cols k a b s t journal ↔
    t.logs = s.logs ++ journal ∧ t.current = assign (assign s.current 1 (cols.total b))
      (LP.units k) (cols.balance b k) ∧
    cols.limits b = cols.limits a ∧
    cols.balance b = assign (cols.balance a) k (cols.balance b k) ∧
    cols.total b < modulus ∧ cols.balance b k < modulus :=
  ⟨fun h => ⟨h.logs,h.current,h.unchanged,h.others,h.fits,h.width⟩,
   fun ⟨l,c,u,o,f,w⟩ => ⟨l,c,u,o,f,w⟩⟩

def Runtime (cols : Columns σ) (c : Bytes) (ds : List (Endpoint σ))
    (pre : σ → Storage.State → Prop := Ready cols) : Prop :=
  ∃ p rows, FixedEntry.Checked c p (ds.map Endpoint.header) rows ∧
    ∀ d ∈ ds, if d.header.view then Reader cols c p d
      else WidthGuard.LinkedHeaderFor c p (premise cols pre d) (after cols) d

private theorem combined {selectPair : Endpoint σ → Bool} {pre : σ → Storage.State → Prop} {actions : List WidthGuard.Trace}
    (ok : FixedEntry.Checked c p (ds.map Endpoint.header) rows)
    (scan : jumpdests c = labels) (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (readers : pick ds reads = ds.filter fun d => d.header.view && !selectPair d)
    (writers : pick ds writes = ds.filter fun d => !d.header.view)
    (same : ((pick ds reads).map propose).map (endpoint cols) = pick ds reads)
    (paths : Surface.check c p labels (((pick ds reads).map propose).map (field cols))
      (pick tags reads) ts = true)
    (trace : Surface.semantics (((pick ds reads).map propose).map (field cols)) ts)
    (length : (pick ds writes).length = writes.length)
    (code : verifyHeaders WidthGuard.checkHeader c p labels (pick ds writes) (pick tags writes) actions = true)
    (replay : obligations (fun d => WidthGuard.ImplementsFor (premise cols pre d) (after cols) d) (pick ds writes) actions)
    (other : ∀ d ∈ ds, d.header.view = true → selectPair d = true → Reader cols c p d) :
    Runtime cols c ds pre := by
  have read : ∀ d ∈ ((pick ds reads).map propose).map (endpoint cols),
      Surface.View c p d (Ready cols) := by
    apply views ok scan paths trace
    · rw [same]; exact List.map_subset _ (pick_subset ds)
    · change ((pick ds reads).map propose).map ((fun d => FixedEntry.tag d.header) ∘ endpoint cols) = _
      rw [← List.map_map,same,← wire,pick_map]
  have write := FrameProof.certifyHeaders WidthGuard.checkHeader (Q := fun d => WidthGuard.LinkedHeaderFor c p (premise cols pre d) (after cols) d)
    ok scan wire length code replay (fun e m s h b a => WidthGuard.linkHeaderFor e m s h b a)
  rw [same,readers] at read
  rw [writers] at write
  refine ⟨_,_,ok,?_⟩
  intro d mem
  split
  next h =>
    by_cases paired : selectPair d = true
    · exact other _ mem h paired
    exact Or.inl (read _ (List.mem_filter.mpr ⟨mem,by simp [h,paired]⟩))
  next h => exact write.2 _ (List.mem_filter.mpr ⟨mem,by simpa using h⟩)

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
    (replay : obligations (fun d => WidthGuard.ImplementsFor (premise cols pre d) (after cols) d) (pick ds writes) actions) :
    Runtime cols c ds pre := by
  apply combined (selectPair := fun _ => false) ok scan wire _ writers same paths trace length code replay
  · simp
  · simpa using readers

theorem assemblePairs {pairs : List Nat} {queries : List FrameProof.Emit}
    {pre : σ → Storage.State → Prop} {actions : List WidthGuard.Trace}
    (ok : FixedEntry.Checked c p (ds.map Endpoint.header) rows)
    (scan : jumpdests c = labels) (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (readers : pick ds reads = ds.filter fun d => d.header.view && !pairView d)
    (writers : pick ds writes = ds.filter fun d => !d.header.view)
    (same : ((pick ds reads).map propose).map (endpoint cols) = pick ds reads)
    (paths : Surface.check c p labels (((pick ds reads).map propose).map (field cols))
      (pick tags reads) ts = true)
    (trace : Surface.semantics (((pick ds reads).map propose).map (field cols)) ts)
    (length : (pick ds writes).length = writes.length)
    (code : verifyHeaders WidthGuard.checkHeader c p labels (pick ds writes) (pick tags writes) actions = true)
    (replay : obligations (fun d => WidthGuard.ImplementsFor (premise cols pre d) (after cols) d) (pick ds writes) actions)
    (splitPairs : pick ds pairs = ds.filter pairView)
    (count : (pick ds pairs).length = pairs.length)
    (queryCode : verifyHeaders PairRead.check c p labels (pick ds pairs) (pick tags pairs) queries = true)
    (queryReplay : obligations (PairRead.matchesSource cols) (pick ds pairs) queries) :
    Runtime cols c ds pre := by
  have valid := FrameProof.certifyHeaders PairRead.check (Q := Reader cols c p)
    ok scan wire count queryCode queryReplay PairRead.link
  rw [splitPairs] at valid
  exact combined (selectPair := pairView) ok scan wire readers writers same paths trace length code replay
    (fun _ mem _ h => valid.2 _ (List.mem_filter.mpr ⟨mem,h⟩))

theorem liftedFailure {α β : Type} (x : Option α) :
    DSL.Fixed.Flow.bind (liftM x) (fun _ => (.fail : DSL.Fixed.Flow β)) = .fail := by
  cases x <;> rfl

theorem safeCredit {x n : Nat} (ok : x + n < 2^256) :
    DSL.Checked.add x n = some (x + n) :=
  ite_eq_left ok

/-- The EVM mask consumes no permission exactly when ADD wraps. -/
theorem finiteWord {x n : Nat} (fit : x < modulus) (bound : n < modulus) :
    n >>> ((flag ((1 + x) % modulus = 0) <<< 8) % modulus) = finiteDebit x n := by
  unfold finiteDebit
  split
  · rename_i maxed
    subst x
    change (n >>> 256) = 0
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt bound]
  · have h : 1 + x < modulus := by unfold modulus at *; omega
    rw [Nat.mod_eq_of_lt h, flag, ite_eq_right (by omega)]
    rfl

theorem safeDebit {x n : Nat} (ok : n ≤ x) :
    DSL.Checked.sub x n = some (x - n) :=
  ite_eq_left ok

theorem exactDebit {x n : Nat} (fit : x < modulus) (ok : n ≤ x) :
    (x + modulus - n) % modulus = x - n :=
  Checked.Plain.sub_word fit ok

theorem deniedDebit {x n : Nat} (short : x < n) :
    DSL.Checked.sub x n = none :=
  ite_eq_right (Nat.not_le_of_lt short)

/-- Match the symbolic opcodes without reducing Keccak on open terms.
A mismatched key is rejected before expensive definitional equality. -/
private opaque hashCell (a b : Nat) :
    {k : Nat // k = keccak (EVM.write 32 a ++ EVM.write 32 b)} := ⟨_,rfl⟩
private def hashWord (a b : Nat) := (hashCell a b).val
private theorem wrapHash (a b : Nat) :
    keccak (EVM.write 32 a ++ EVM.write 32 b) = hashWord a b := (hashCell a b).property.symm

theorem limitKey (x y : Nat) :
    LP.limit x y = (2^161)%modulus ||| keccak (EVM.write 32 x ++ EVM.write 32 y) := rfl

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

/- Instantiate the proof on the syntax of the goal. Definitional inference here
would otherwise run the recursive byte reader and Keccak permutation. -/
open Lean Meta Elab Tactic in
elab "generalize_accounts " h:ident " with " l:ident : tactic => withMainContext do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity ``FrameProof.Flow.eval 9 do throwError "expected account flow"
  let #[_,i,e,time,s,post,flow,_,_] := target.getAppArgs | throwError "expected account flow"
  unless post.consumeMData.isAppOfArity ``Accounts.after 7 do throwError "expected account postcondition"
  let #[ty,cols,d,a,ctx,_,_] := post.consumeMData.getAppArgs | throwError "expected accounts post"
  let valid ← getFVarId h
  let k := mkAppN (mkConst ``Accounts.words) #[ty,cols,a,s,d,ctx,i,e,time,flow,mkFVar valid,mkFVar (← getFVarId l)]
  let .forallE _ premise _ _ ← inferType k | throwError "expected continuation"
  let sol ← mkFreshExprSyntheticOpaqueMVar premise
  goal.assign (mkApp k sol)
  replaceMainGoal [sol.mvarId!]

-- Expand shared symbolic account expressions once with the simp cache
-- enabled before specializing the smaller residual branches to their guards.
macro "normalize_account_events" "[" rules:ident,* "]" : tactic =>
  `(tactic| (normalize_event_terms (false) [$[$rules:ident],*]
             try normalize_events [$[$rules:ident],*]))

macro "replay_account_paths " columns:ident "[" rules:ident,* "]" : tactic => `(tactic|
  (repeat
    apply addWrite
    · constructor
      · check_widths [ackAction]
      intro j f a s req valid
      have senderWidth := f.sender.isLt
      have key := LP.unitKey senderWidth
      -- Project the two assumptions without generating a cases motive.
      -- A motive over eval can normalize the whole open Keccak computation.
      have ready := req.1
      have pair := req.2
      generalize_accounts valid with pair
      intro w bound accepted atPair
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
      try
        have target : w 36 < 2^160 := accepted.2.1
        have targetKey := LP.unitKey target
        have targetFunds := funds _ target
        have targetFits := widths _ target
        obtain ⟨allowed,limitFits⟩ := atPair (by rfl)
        simp only [$columns:ident,limitKey,wrapHash,Surface.message] at allowed limitFits
        have masked := finiteWord limitFits (bound 68)
        have apartSrc := LP.distinct dest (w 4) f.sender.val
        have apartDst := LP.distinct target (w 4) f.sender.val
        simp only [limitKey,wrapHash] at apartSrc apartDst
        have capacity := Sum.credit issued fits dest
        simp only [$columns:ident] at capacity
      clear req pair atPair
      normalize_account_events [ackAction, WidthGuard.acknowledges, Field.decode, Atom.decode, List.range_succ,
        Arithmetic.eval, DSL.Checked.Bin.eval, Normalize.liftNone, Normalize.liftSome,
        arguments, applied, recipient, route, spends, Mutation, expandChange, Transfer, Movement,
        Grant, Delegated, sameKey, limitKey, wrapHash, MemoryPath.eval,
        transferUnits, Normalize.liftBind, liftedFailure, assign, $columns:ident, $[$rules:ident],*]
      all_goals
        intros
        first
        | have _ := capacity
          constructor
          · intro approved
            constructor
            · intro passed
              have permit := safeDebit (Nat.le_of_not_lt approved)
              have paid := safeDebit (Nat.le_of_not_lt passed)
              have enough := capacity (w 36) _ _ paid
              have budget := exactDebit limitFits (Nat.le_of_not_lt approved)
              have debit := exactDebit destFits (Nat.le_of_not_lt passed)
              simp only [permit, paid, budget, debit, safeCredit enough, Nat.mod_eq_of_lt enough,
                Normalize.liftSome, DSL.Fixed.Flow.bind, true_and, ite_true]
              check_account_events
              exact ⟨Nat.lt_of_le_of_lt (Nat.sub_le _ _) limitFits, rfl, _, _, rfl, rfl,
                Nat.lt_of_le_of_lt (Nat.sub_le _ _) destFits, enough⟩
            · intro short
              simp only [deniedDebit short, Normalize.liftNone, DSL.Fixed.Flow.bind]
          · intro short
            simp only [deniedDebit short, Normalize.liftNone, DSL.Fixed.Flow.bind,
              Normalize.bindAssoc, liftedFailure]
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
              left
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
            left
            exact ⟨_, y, rfl, rfl, by assumption, fit⟩
        | finish_events
   exact True.intro))

open Lean Meta Elab Inference

open Tactic in
elab "replay_accounts " columns:ident : tactic => withMainContext do
  let cols ← elabTerm columns none
  let rules ← Update.eventRules (← mkAppM ``Columns.events #[cols])
  evalTactic (← `(tactic| replay_account_paths $columns [$[$rules:ident],*]))

/-- Propose the logical columns on the shared symbols of the Fixed API.
Replay checks both complete account functions, including untouched keys. -/
private def plan (cols state ctx d : Expr) : MetaM Expr := do
  let fields ← elements d.appFn!.appArg!
  -- Moves and grants have the same ABI. Only moves bind a checked debit.
  let pairSignature ← isDefEq d.appFn!.appArg! (← mkListLit (mkConst ``Field)
      [mkApp (mkConst ``Field.scalar) (mkConst ``Atom.address),
       mkApp (mkConst ``Field.scalar) (mkConst ``Atom.uint)])
  let delegated ← isDefEq d.appFn!.appArg! (← mkListLit (mkConst ``Field)
      [mkApp (mkConst ``Field.scalar) (mkConst ``Atom.address),
       mkApp (mkConst ``Field.scalar) (mkConst ``Atom.address),
       mkApp (mkConst ``Field.scalar) (mkConst ``Atom.uint)])
  unless pairSignature || delegated do
    for f in fields do
      let field ← whnf f
      unless field.isAppOf ``Field.scalar && (← whnf field.appArg!).isConstOf ``Atom.uint do
        throwError "expected uint256 inputs or (address, uint256) for a move or grant"
  let decls := fields.map fun _ => (`arg,fun _ => pure (mkConst ``Nat))
  withLocalDeclsD decls fun args => do
    let sender := mkApp (mkConst ``Context.sender) ctx
    let total ← mkAppM ``Columns.total #[cols,state]
    let funds ← mkAppM ``Columns.balance #[cols,state,sender]
    let call := mkAppN d.appArg! (#[state,ctx] ++ args)
    if delegated then
      let bind := (← zetaReduce call.headBeta).headBeta.consumeMData
      unless bind.isAppOf ``Bind.bind do throwError "expected a checked movement"
      return ← withLocalDeclD `moved (← mkArrow (mkConst ``Nat) (mkConst ``Nat)) fun moved => do
        let available ← mkAppM ``Columns.limits #[cols,state,args[0]!,sender]
        let debit ← mkAppM ``finiteDebit #[available,args[2]!]
        Update.withPrefix ctx args #[available,debit] (mkApp bind.appArg! moved) fun temps tests body => do
          let op ← match tests with
            | #[.sub (.slot 0) (.arg 2)] => pure Update.Test.sub
            | #[.sub (.slot 0) (.slot 1)] => pure Update.Test.subFinite
            | _ => throwError "expected a checked debit of the permission for the current caller"
          let result ← whnf body
          unless result.isAppOf ``DSL.Fixed.Flow.done do throwError "expected a local update"
          let post ← mkAppM ``DSL.Fixed.Result.state #[result.appArg!]
          let table ← whnf (← mkAppM ``Columns.limits #[cols,post])
          let updated := (mkApp2 table args[0]! sender).headBeta.consumeMData
          unless updated.isAppOf ``ite && (← isDefEq updated.appFn!.appArg! temps[0]!) do
            throwError "expected a pair debit"
          mkAppM ``Update.Plan.mk #[← mkAppM ``Endpoint.header #[d],
            toExpr [op (.slot 2) (.arg 2)], toExpr [(2, Update.Source.temp 0)],
            ← Update.emissions ctx args result.appArg!]
    if pairSignature then
      let bind := (← zetaReduce call.headBeta).headBeta.consumeMData
      unless bind.isAppOf ``Bind.bind do
        let result ← whnf bind
        unless result.isAppOf ``DSL.Fixed.Flow.done do throwError "expected a move or pair assignment"
        let post ← mkAppM ``DSL.Fixed.Result.state #[result.appArg!]
        let cell ← whnf (← mkAppM ``Columns.limits #[cols,post])
        let updated := (mkApp2 cell sender args[0]!).headBeta.consumeMData
        unless updated.isAppOf ``ite && (← isDefEq updated.appFn!.appArg! args[1]!) do
          throwError "expected a pair assignment of the second argument"
        -- Logical column 2 is a pair, distinct from the two numeric columns.
        return ← mkAppM ``Update.Plan.mk #[← mkAppM ``Endpoint.header #[d],
          toExpr ([] : List Update.Test), toExpr [(2, Update.Source.arg 1)],
          ← Update.emissions ctx args result.appArg!]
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
