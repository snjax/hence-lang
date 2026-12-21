import Hence.IR.Auto.ErrorRules
import Hence.IR.Auto.Deferred
import Hence.IR.Auto.Batch.AccountWrites
import Hence.IR.Auto.Batch.AddressLocal

/-! Local actions over a scalar/balance prefix and a disjoint binary table.
Replay relates the entire logical table and the exact physical write. A
delegated debit needs only its input cell. No global hash axiom is used. -/
namespace Hence.IR.Auto.Batch.PairWrites
open EVM DSL.Fixed FrameProof
variable {guarded : Bool} {σ : Type} {pairs : σ → Nat → Nat → Nat} {events : List Event}
  {encode : σ → List Nat}

def cell (h : Header) (sender : Nat) (w : Nat → Nat) : Nat × Nat :=
  if Accounts.spends h then (w 4, sender) else (sender, w 4)

def owns (pairs : σ → Nat → Nat → Nat) (a : σ) (s : Storage.State)
    (owner spender : Nat) :=
  s.current (LP.limit owner spender) = pairs a owner spender ∧ pairs a owner spender < modulus

def premise (encode : σ → List Nat) (pairs : σ → Nat → Nat → Nat)
    (d : Endpoint σ) : WidthGuard.InputPre σ :=
  fun f a s => Eventful.Ready (Words encode) encode a s ∧
    (WidthGuard.accepted d.header (World.Pure.input f) = true →
      Accounts.spends d.header → owns pairs a s (WP.words (World.Pure.input f) 4) f.sender.val)

def effect (encode : σ → List Nat) (pairs : σ → Nat → Nat → Nat) (key : Nat × Nat)
    (a b : σ) (s t : Storage.State) :=
  let n := pairs b key.1 key.2
  pairs b = (fun x y => if x = key.1 ∧ y = key.2 then n else pairs a x y) ∧
  t.current = overlay (encode b) (assign s.current (LP.limit key.1 key.2) n)

def result (events : List Event) (encode : σ → List Nat) (pairs : σ → Nat → Nat → Nat)
    (h : Header) (ctx : Context) (w : Nat → Nat) (a : σ) (s t : Storage.State) :
    DSL.Fixed.Flow (DSL.Fixed.Result σ) → Prop
  | .done r => r.values = (if WidthGuard.acknowledges h then [1] else []) ∧
      r.logs.all (Eventful.legal events) = true ∧
      t.logs = s.logs ++ r.logs.map (Eventful.encodeLog ctx.self) ∧
      effect encode pairs (cell h ctx.sender w) a r.state s t
  | _ => False

def expected (events : List Event) (encode : σ → List Nat) (pairs : σ → Nat → Nat → Nat)
    (d : Endpoint σ) (a : σ) (ctx : Context) (w : Nat → Nat) (s : Storage.State) : LocalPost :=
  fun rev t =>
    let out := d.admit a ctx (arguments d.header w)
    if rev then t = s ∧ out = .fail else result events encode pairs d.header ctx w a s t out

def after (events : List Event) (encode : σ → List Nat) (pairs : σ → Nat → Nat → Nat) : PostFor σ :=
  fun d a ctx i => expected events encode pairs d a ctx (WP.words i)

def rejection {α : Type} : DSL.Fixed.Flow α → Prop
  | .fail | .reason _ => True
  | _ => False

def explanation {α : Type} : DSL.Fixed.Flow α → Bytes
  | .reason msg => msg.encode
  | _ => []

/-- Checked arithmetic, even when it rejects, cannot inject an ABI error.
    This handles the success continuation without splitting on every Option. -/
theorem explainLift {α β : Type} (x : Option α) (k : α → DSL.Fixed.Flow β)
    (ok : ∀ a, explanation (k a) = []) :
    explanation (DSL.Fixed.Flow.bind (liftM x) k) = [] := by
  cases x with
  | none => rfl
  | some a => exact ok a

theorem explainFail {α : Type} : explanation (α := α) .fail = [] := rfl
theorem explainDone {α : Type} (x : α) : explanation (.done x) = [] := rfl
theorem explainReason {α : Type} (msg : Reason) :
    explanation (α := α) (.reason msg) = msg.encode := rfl

def wire (d : Endpoint σ) (a : σ) (ctx : Context) (w : Nat → Nat) :=
  explanation (d.admit a ctx (arguments d.header w))

def typedExpected (events : List Event) (encode : σ → List Nat) (pairs : σ → Nat → Nat → Nat)
    (d : Endpoint σ) (a : σ) (ctx : Context) (w : Nat → Nat) (s : Storage.State) : LocalPost :=
  fun rev t =>
    let out := d.admit a ctx (arguments d.header w)
    if rev then t = s ∧ rejection out else result events encode pairs d.header ctx w a s t out

def typedAfter (events : List Event) (encode : σ → List Nat) (pairs : σ → Nat → Nat → Nat) : PostFor σ :=
  fun d a ctx i => typedExpected events encode pairs d a ctx (WP.words i)

def why (d : Endpoint σ) (a : σ) (ctx : Context) (i : Input) :=
  wire d a ctx (WP.words i)

def directResult (events : List Event) (encode : σ → List Nat)
    (h : Header) (ctx : Context) (s t : Storage.State) :
    DSL.Fixed.Flow (DSL.Fixed.Result σ) → Prop
  | .done r => r.values = (if WidthGuard.acknowledges h then [1] else []) ∧
      r.logs.all (Eventful.legal events) = true ∧
      t.logs = s.logs ++ r.logs.map (Eventful.encodeLog ctx.self) ∧
      t.current = overlay (encode r.state) s.current
  | _ => False


def delayedExpected (table : Bool) (events : List Event) (encode : σ → List Nat) (pairs : σ → Nat → Nat → Nat)
    (d : Endpoint σ) (a : σ) (ctx : Context) (w : Nat → Nat) (s : Storage.State) : LocalPost :=
  fun rev t =>
    let out := d.admit a ctx (arguments d.header w)
    if rev then t = s ∧ rejection out
    else if table then result events encode pairs d.header ctx w a s t out
    else directResult events encode d.header ctx s t out

def delayedAfter (table : Bool) (events : List Event) (encode : σ → List Nat)
    (pairs : σ → Nat → Nat → Nat) : PostFor σ :=
  fun d a ctx i => delayedExpected table events encode pairs d a ctx (WP.words i)

abbrev Barrier (σ : Type) := Endpoint σ → σ → Context → List Nat → Bool

def Delayed (table : Bool) (barrier : Barrier σ)
    (events : List Event) (encode : σ → List Nat) (pairs : σ → Nat → Nat → Nat)
    (c : Bytes) (p : Bucket.Plan) (d : Endpoint σ) (guarded : Bool := true) :=
  WidthGuard.supported d.header = true ∧
    Deferred.LinkedFor c p (premise encode pairs d) (delayedAfter table events encode pairs)
      barrier d (WidthGuard.acknowledges d.header) guarded why

def DeferredBody (table : Bool) (barrier : Barrier σ) (events : List Event)
    (encode : σ → List Nat) (pairs : σ → Nat → Nat → Nat) (d : Endpoint σ) :=
  Deferred.ImplementsFor (premise encode pairs d) (delayedAfter table events encode pairs) barrier why d

theorem certifyDeferred {c : Bytes} {p : Bucket.Plan} {rows : List FixedEntry.Row}
    {ds : List (Endpoint σ)} {labels tags : List Nat} {table : Bool} {barrier : Barrier σ}
    (indices : List Nat) (ts : List Deferred.Trace)
    (entry : FixedEntry.Checked c p (ds.map Endpoint.header) rows guarded)
    (scan : jumpdests c = labels)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (count : (pick ds indices).length = indices.length)
    (paths : verifyHeaders (Deferred.checkHeader guarded) c p labels (pick ds indices) (pick tags indices) ts = true)
    (model : obligations (DeferredBody table barrier events encode pairs) (pick ds indices) ts) :
    ∀ d ∈ pick ds indices, Delayed table barrier events encode pairs c p d guarded :=
  (certifyHeaders (Deferred.checkHeader guarded)
    (P := DeferredBody table barrier events encode pairs)
    (Q := fun d => Delayed table barrier events encode pairs c p d guarded)
    entry scan wire count paths model (fun h m s id ok imp => Deferred.link h m s id ok imp)).2

def Linked (events : List Event) (encode : σ → List Nat) (pairs : σ → Nat → Nat → Nat)
    (c : Bytes) (p : Bucket.Plan) (d : Endpoint σ) (guarded : Bool := true) :=
  ∃ typed : Bool, WidthGuard.supported d.header = true ∧
    WidthGuard.LinkedFor c p (premise encode pairs d)
      (if typed then typedAfter events encode pairs else after events encode pairs)
      d (WidthGuard.acknowledges d.header) guarded (if typed then why else fun _ _ _ _ => [])

def Implements (events : List Event) (encode : σ → List Nat) (pairs : σ → Nat → Nat → Nat)
    (d : Endpoint σ) :=
  WidthGuard.ImplementsFor (premise encode pairs d) (after events encode pairs) d

/-- If the static execution reaches the write immediately, the eager
    replay theorem suffices. Check the actual barrier on every such row. -/
def Always (barrier : Barrier σ) : List (Endpoint σ) → Prop
  | [] => True
  | d :: ds => (∀ a msg args, barrier d a msg args = true) ∧ Always barrier ds

/-- Partition the ABI independently of the optimizer's row classification.
    Eager bodies are legal only when the static source program must fault.
    Deferred bodies are tied to the same function as the source checker. -/
def StaticPaths (barrier : Barrier σ) (events : List Event)
    (encode : σ → List Nat) (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop)
    (c : Bytes) (p : Bucket.Plan) (ds : List (Endpoint σ)) (guarded : Bool := true) :=
  ∃ views direct paired later spends : List Nat,
    (views ++ direct ++ paired ++ later ++ spends).Perm (List.range ds.length) ∧
    (pick ds views).all (fun d => d.header.view) = true ∧
    Always barrier (pick ds (direct ++ paired)) ∧
    (∀ d ∈ pick ds direct, WidthGuard.LinkedHeader c p
      (Eventful.Ready (fun a => Words encode a ∧ safe a) encode) (Eventful.WithReply events encode)
      d guarded) ∧
    (∀ d ∈ pick ds paired, Linked events encode pairs c p d guarded) ∧
    (∀ d ∈ pick ds later, Delayed false barrier events encode pairs c p d guarded) ∧
    (∀ d ∈ pick ds spends, Delayed true barrier events encode pairs c p d guarded)

theorem certify {c : Bytes} {p : Bucket.Plan} {rows : List FixedEntry.Row}
    {ds : List (Endpoint σ)} {labels tags : List Nat}
    (indices : List Nat) (ts : List WidthGuard.Trace)
    (entry : FixedEntry.Checked c p (ds.map Endpoint.header) rows guarded)
    (scan : jumpdests c = labels)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (count : (pick ds indices).length = indices.length)
    (paths : verifyHeaders (WidthGuard.checkHeaderAt guarded) c p labels (pick ds indices) (pick tags indices) ts = true)
    (model : obligations (Implements events encode pairs) (pick ds indices) ts) :
    ∀ d ∈ pick ds indices, Linked events encode pairs c p d guarded :=
  (certifyHeaders (WidthGuard.checkHeaderAt guarded)
    (P := Implements events encode pairs) (Q := fun d => Linked events encode pairs c p d guarded)
    entry scan wire count paths model (fun h m s id ok imp => ⟨false, WidthGuard.linkHeaderFor h m s id ok imp⟩)).2

abbrev Trace := WidthGuard.Trace ⊕ GuardPrefix.Trace

def checkTrace (guarded : Bool) (c : Bytes) (p : Bucket.Plan) (labels : List Nat)
    (tag : Nat) (h : Header) : Trace → Bool
  | .inl plain => WidthGuard.checkHeaderAt guarded c p labels tag h plain
  | .inr typed => GuardPrefix.checkHeader guarded c p labels tag h typed

def ImplementsTrace (events : List Event) (encode : σ → List Nat) (pairs : σ → Nat → Nat → Nat)
    (d : Endpoint σ) : Trace → Prop
  | .inl tr => Implements events encode pairs d tr
  | .inr tr => GuardPrefix.ImplementsFor (premise encode pairs d) (typedAfter events encode pairs) why d tr

theorem certifyTrace {c : Bytes} {p : Bucket.Plan} {rows : List FixedEntry.Row}
    {ds : List (Endpoint σ)} {labels tags : List Nat}
    (indices : List Nat) (ts : List Trace)
    (entry : FixedEntry.Checked c p (ds.map Endpoint.header) rows guarded)
    (scan : jumpdests c = labels)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (count : (pick ds indices).length = indices.length)
    (paths : verifyHeaders (checkTrace guarded) c p labels (pick ds indices) (pick tags indices) ts = true)
    (model : obligations (ImplementsTrace events encode pairs) (pick ds indices) ts) :
    ∀ d ∈ pick ds indices, Linked events encode pairs c p d guarded :=
  (certifyHeaders (checkTrace guarded)
    (P := ImplementsTrace events encode pairs) (Q := fun d => Linked events encode pairs c p d guarded)
    entry scan wire count paths model (by
      intro d tag t h m s id ok imp
      cases t with
      | inl plain => exact ⟨false, WidthGuard.linkHeaderFor (tr := plain) h m s id ok imp⟩
      | inr typed => exact ⟨true, GuardPrefix.link (tr := typed) h m s id ok imp⟩)).2

theorem symbolic {d : Endpoint σ} {a : σ} {ctx : Context} {i : Input} {s : Storage.State}
    {e : Storage.Env} {time : Nat} {flow : FrameProof.Flow}
    (valid : WidthGuard.accepted d.header i = true)
    (fits : Fits encode a s)
    (atKey : Accounts.spends d.header → owns pairs a s (WP.words i 4) ctx.sender)
    (step : ∀ w : Nat → Nat, (∀ k, w k < 2^256) → d.header.accepts (arguments d.header w) = true →
      (Accounts.spends d.header → owns pairs a s (w 4) ctx.sender) →
      let initial := {s with current := overlay (encode a) s.current}
      flow.eval w i e time initial (expected events encode pairs d a ctx w initial) [] initial) :
    flow.eval (WP.words i) i e time s (after events encode pairs d a ctx i s) [] s := by
  have h := step (WP.words i) (fun _ => WidthGuard.uint _) valid atKey
  dsimp only at h
  rw [← expand fits] at h
  exact h

theorem symbolicTyped {d : Endpoint σ} {a : σ} {ctx : Context} {i : Input} {s : Storage.State}
    {e : Storage.Env} {time : Nat} {flow : GuardPrefix}
    (valid : WidthGuard.accepted d.header i = true)
    (fits : Fits encode a s)
    (atKey : Accounts.spends d.header → owns pairs a s (WP.words i 4) ctx.sender)
    (step : ∀ w : Nat → Nat, (∀ k, w k < 2^256) → d.header.accepts (arguments d.header w) = true →
      (Accounts.spends d.header → owns pairs a s (w 4) ctx.sender) →
      let initial := {s with current := overlay (encode a) s.current}
      flow.eval w i e time initial (typedExpected events encode pairs d a ctx w initial) (wire d a ctx w) [] initial []) :
    flow.eval (WP.words i) i e time s (typedAfter events encode pairs d a ctx i s) (why d a ctx i) [] s [] := by
  have h := step (WP.words i) (fun _ => WidthGuard.uint _) valid atKey
  dsimp only at h
  rw [← expand fits] at h
  exact h

theorem symbolicDeferred {table ro : Bool} {barrier : Barrier σ} {d : Endpoint σ} {a : σ} {ctx : Context} {i : Input} {s : Storage.State}
    {e : Storage.Env} {time : Nat} {flow : Deferred}
    (valid : WidthGuard.accepted d.header i = true)
    (fits : Fits encode a s)
    (atKey : Accounts.spends d.header → owns pairs a s (WP.words i 4) ctx.sender)
    (step : ∀ w : Nat → Nat, (∀ k, w k < 2^256) → d.header.accepts (arguments d.header w) = true →
      (Accounts.spends d.header → owns pairs a s (w 4) ctx.sender) →
      let initial := {s with current := overlay (encode a) s.current}
      flow.eval ro (ro && barrier d a ctx (arguments d.header w)) w i e time initial
        (delayedExpected table events encode pairs d a ctx w initial) (wire d a ctx w) [] initial []) :
    flow.eval ro (ro && barrier d a ctx (arguments d.header (WP.words i))) (WP.words i) i e time s
      (delayedAfter table events encode pairs d a ctx i s) (why d a ctx i) [] s [] := by
  have h := step (WP.words i) (fun _ => WidthGuard.uint _) valid atKey
  dsimp only at h
  rw [← expand fits] at h
  exact h

theorem storeAbove (xs : List Nat) (s : Nat → Nat) (x y v : Nat) (size : xs.length ≤ 2^161) :
    assign (overlay xs s) (LP.limit x y) v = overlay xs (assign s (LP.limit x y) v) := by
  funext k
  by_cases e : k = LP.limit x y
  · simp [assign,overlay,e,List.getElem?_eq_none (Nat.le_trans size (LP.limit_ge x y))]
  simp [assign,overlay,e]

theorem readAbove (xs : List Nat) (s : Nat → Nat) (x y : Nat) (size : xs.length ≤ 2^161) :
    overlay xs s (LP.limit x y) = s (LP.limit x y) := by
  simp [overlay,List.getElem?_eq_none (Nat.le_trans size (LP.limit_ge x y))]

theorem asKey (x y : Nat) :
    (1 <<< 161) % modulus ||| keccak (EVM.write 32 x ++ EVM.write 32 y) = LP.limit x y := rfl

end Hence.IR.Auto.Batch.PairWrites

namespace Hence.IR.Auto.Batch.PairWrites
open FrameProof AddressTail DSL.Fixed Lean Elab Tactic

/-- Fold only the complete key expression. Reversed inputs remain distinct
during simplification, even on a path whose postcondition will be rejected. -/
theorem literalKey (x y : Nat) :
    2923003274661805836407369665432566039311865085952 % EVM.modulus |||
      EVM.keccak (EVM.write 32 x ++ EVM.write 32 y) = LP.limit x y := rfl

-- With PUSH21 the mask has already been reduced modulo the word size by simp.
theorem reducedKey (x y : Nat) :
    2923003274661805836407369665432566039311865085952 |||
      EVM.keccak (EVM.write 32 x ++ EVM.write 32 y) = LP.limit x y := rfl

theorem skipAbove (xs : List Nat) (b : Nat → Nat) (x y : Nat) (size : xs.length ≤ 2^160) :
    (AddressTail.encode xs b)[LP.limit x y]? = none := by
  apply List.getElem?_eq_none
  rw [AddressTail.length]
  have := LP.limit_ge x y
  omega

theorem below (base a x y : Nat) (short : base ≤ 2^160) (width : a < 2^160) :
    base + a ≠ LP.limit x y := by
  have := LP.limit_ge x y
  omega

/-- DIV removes the debit only when the allowance wraps. The EVM and
    Nat both define unsigned division by zero to return zero. -/
theorem finiteQuotient {x n : Nat} (fits : x < EVM.modulus) :
    n / EVM.flag ((1+x) % EVM.modulus ≠ 0) = finiteDebit x n := by
  unfold finiteDebit
  split
  · subst x
    change n / 0 = 0
    exact Nat.div_zero n
  · rw [Nat.mod_eq_of_lt (show 1 + x < EVM.modulus by unfold EVM.modulus at *; omega)]
    rw [EVM.flag, ite_eq_left (by omega), Nat.div_one]

/-- The complement and wrapping increment agree under a zero test.
    Reuse the same conditional debit and division rules for both layouts. -/
theorem complementGuard {x : Nat} (fits : x < EVM.modulus) :
    (0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff - x = 0) ↔
      ((1+x) % EVM.modulus = 0) := by
  -- simp reduces the constant subtraction before matching the guard.
  change (EVM.modulus - 1 - x = 0) ↔ _
  by_cases h : x = EVM.modulus - 1
  · subst x
    decide
  · rw [Nat.mod_eq_of_lt (show 1+x < EVM.modulus by unfold EVM.modulus at *; omega)]
    unfold EVM.modulus at *
    omega

/-- Specialize a conditional debit using the actual word guard in the path.
    Neither rule applies to a branch with an unrelated stack operand. -/
theorem waived {x n : Nat} (fits : x < 2^256) (h : (1+x) % 2^256 = 0) :
    finiteDebit x n = 0 := by
  simpa [EVM.modulus, h, EVM.flag] using (finiteQuotient (n:=n) fits).symm

theorem charged {x n : Nat} (fits : x < 2^256) (h : (1+x) % 2^256 ≠ 0) :
    finiteDebit x n = n := by
  simpa [EVM.modulus, h, EVM.flag] using (finiteQuotient (n:=n) fits).symm

/-- The early guard compares the original requested amount. Only at MAX
    does the debit differ, and a word cannot exceed that allowance. -/
theorem earlyDebit {x n : Nat} (ok : ¬ x < n) (fits : x < EVM.modulus) :
    DSL.Checked.sub x (finiteDebit x n) = some ((x + 2^256 - finiteDebit x n) % 2^256) := by
  apply AddressTail.rawDebit _ fits
  unfold finiteDebit
  split <;> omega

theorem earlyFailure {x n : Nat} (bad : x < n) (fits : n < EVM.modulus) :
    DSL.Checked.sub x (finiteDebit x n) = none := by
  apply AddressTail.refuseDebit
  unfold finiteDebit EVM.modulus at *
  split <;> omega

theorem finiteBound {x n : Nat} (h : n < EVM.modulus) : finiteDebit x n < EVM.modulus := by
  unfold finiteDebit
  split
  · decide
  exact h

open Lean Meta Elab Tactic in
elab "generalize_pair " h:ident " from " fits:ident " with " l:ident : tactic => withMainContext do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  let deferred := target.isAppOfArity ``Deferred.eval 13
  let typed := deferred || target.isAppOfArity ``GuardPrefix.eval 11
  unless typed || target.isAppOfArity ``FrameProof.Flow.eval 9 do throwError "expected account flow"
  let all := target.getAppArgs
  let args := if deferred then all.extract 2 all.size else all
  let #[_,i,e,time,s,post] := args.extract 0 6 | throwError "expected account flow"
  let flow := args[if typed then 7 else 6]!
  let post := post.consumeMData
  unless post.isAppOfArity (if deferred then ``delayedAfter else if typed then ``typedAfter else ``after)
      (if deferred then 10 else 9) do
    throwError "expected account postcondition"
  let #[events,cols,pairs,d,a,ctx,_,_] := post.getAppArgs.extract (if deferred then 2 else 1) post.getAppArgs.size | throwError "expected accounts post"
  let valid ← getFVarId h
  let lemma := mkAppN (mkConst (if deferred then ``symbolicDeferred else if typed then ``symbolicTyped else ``symbolic))
    #[post.getAppArgs[0]!,pairs,events,cols]
  let lemma := if deferred then mkAppN lemma #[post.getAppArgs[1]!,all[0]!,all[1]!.appArg!.getBoundedAppFn 4] else lemma
  let k := mkAppN lemma #[d,a,ctx,i,s,e,time,flow,mkFVar valid,mkFVar (← getFVarId fits),mkFVar (← getFVarId l)]
  let .forallE _ premise _ _ ← inferType k | throwError "expected continuation"
  let sol ← mkFreshExprSyntheticOpaqueMVar premise
  goal.assign (mkApp k sol)
  replaceMainGoal [sol.mvarId!]

syntax "replay_pair_updates " ident " with " ident " using " "[" ident,* "]"
    (&"errors" ident)? (&"nativeHashes")? : tactic

elab_rules : tactic
| `(tactic| replay_pair_updates $store:ident with $events:ident using [$extra:ident,*]
    $[errors $errors:ident]? $[nativeHashes%$fast]?) =>
    withMainContext do
  let es ← elabTerm events none
  let rules := #[store, events] ++ (← Update.eventRules es) ++ extra.getElems
  let baseRules := rules.size
  let rules ← if let some errs := errors then do
    let check ← if fast.isSome then `(tactic| native_decide) else `(tactic| decide +kernel)
    pure (rules ++ (← FrameProof.errorRules (← elabTerm errs none) check))
  else pure rules
  -- Typed paths branch on the debit precondition before arithmetic.
  -- Preserve the DSL sub-expression until checking its actual result.
  let target := (← instantiateMVars (← getMainTarget))
  let immediate := target.find? (fun e => e.isAppOf ``DeferredBody && e.getAppNumArgs ≥ 2 &&
      (e.getAppArgs[1]!).isConstOf ``Bool.false)
  -- A deferred path with an empty error catalog has ordinary checked
  -- debits, but still needs to certify that its revert data is empty.
  let raw := rules.size == baseRules || immediate.isSome
  let debit ← if raw then `(tactic| normalize_debit) else `(tactic| skip)
  -- CHECK_FIRST lifts to an explicit guard plus a raw SUB. Only then may
  -- the guard replace the checked source debit. In a checked trace the
  -- evaluator itself supplies sub = none / sub = some z at each branch.
  -- Keep the same expression on the source side for that substitution.
  let early := if raw then #[mkIdent ``earlyDebit, mkIdent ``earlyFailure] else #[]
  -- simp_all clears reflexive error layouts on typed paths. Later
  -- event and denial passes still refer to those local declarations.
  let refinePath ← if errors.isSome then
    `(tactic| simp only [*, ↓reduceIte, Normalize.liftNone, Normalize.liftSome,
      DSL.Fixed.Flow.bind, true_and, EVM.modulus])
  else
    `(tactic| simp_all only [↓reduceIte, Normalize.liftNone, Normalize.liftSome,
      DSL.Fixed.Flow.bind, true_and, EVM.modulus])
  let denials ← if errors.isNone then `(tactic| skip) else
    `(tactic|
      (try simp only [explainReason, explainFail, explainDone, Reason.encode, $[$rules:ident],*]
       repeat' first | apply explainLift | (intro) | (rfl)))
  -- A reversed pair must fail at the key equality. Avoid normalizing an
  -- open Keccak permutation while looking for a definitional match.
  let unfoldKey : Meta.Config → ConstantInfo → CoreM Bool := fun cfg info =>
    if cfg.transparency == .default && (info.name == ``EVM.keccak || info.name == ``LP.limit)
    then pure false else Meta.canUnfoldDefault cfg info
  Meta.withCanUnfoldPred unfoldKey do
    evalTactic (← `(tactic|
    (replay_each_endpoint
        constructor
        · check_widths [ackAction]
        intro j f a s ready valid
        have fits := ready.1.1
        have bounds := ready.1.2
        have senderWidth := f.sender.isLt
        have key := ready.2 valid
        generalize_pair valid from fits with key
        intro w bound accepted atPair
        first | unfold expected Endpoint.admit | unfold typedExpected wire Endpoint.admit
              | unfold delayedExpected wire Endpoint.admit
        simp only [accepted,↓reduceIte]
        simp [action,ackAction,Header.accepts,Header.layout,Field.layout,
          arguments,DSL.Fixed.accepts,Atom.accepts,List.range_succ] at accepted
        simp [FrameProof.Words, EVM.modulus, AddressTail.limits, $[$rules:ident],*] at bounds
        have amount := bound 36
        try
          have src : w 4 < 2^160 := accepted.1
          have dst : w 36 < 2^160 := accepted.2.1
          obtain ⟨allowed,limitFits⟩ := atPair (by rfl)
          simp only [$[$rules:ident],*,Surface.message] at allowed limitFits
          have masked := Accounts.finiteWord limitFits (bound 68)
          have sameGuard := complementGuard limitFits
          have quotient := finiteQuotient (n:=w 68) limitFits
          have amount68 : w 68 < EVM.modulus := bound 68
          have first := bounds.2 _ src
          have last := bounds.2 _ dst
        try
          have dst : w 4 < 2^160 := accepted.1
          have first := bounds.2 _ senderWidth
          have last := bounds.2 _ dst
        clear ready fits atPair valid key
        focus
          normalize_event_steps (false, false) [ackAction, WidthGuard.acknowledges, Field.decode, Atom.decode,
            List.range_succ, Arithmetic.eval, DSL.Checked.Bin.eval, Normalize.liftNone,
            Normalize.liftSome, arguments, Deferred.eval, directResult, result, effect, cell, Accounts.spends,
            asKey, literalKey, reducedKey, skipAbove, below, finiteBound, GuardPrefix.eval, requireOr, ErrorDecl.accepts,
            Reason.encode, explainReason, explainFail, explainDone, explainLift, rejection, MemoryPath.eval, MemoryPath.evalBranch,
            AddressTail.limits, AddressTail.store,
            AddressTail.index, AddressTail.indexR, AddressTail.keyOf, AddressTail.observe, storeAbove, readAbove, transferUnits,
            Normalize.liftBind, Normalize.bindAssoc, Accounts.liftedFailure, $[$rules:ident],*]
          repeat' first | apply And.intro | intro
          all_goals try simp (disch := assumption) only [waived, charged, noDebit, $[$early:ident],*,
            Normalize.liftSome, Normalize.liftNone, DSL.Fixed.Flow.bind, sameStore]
          all_goals try $debit:tactic
          all_goals try $refinePath:tactic
          all_goals try normalize_noop
          all_goals try normalize_event_steps (true, false) [Normalize.bindAssoc, Accounts.liftedFailure,
            Normalize.liftNone, Normalize.liftSome, assign, $[$rules:ident],*]
          all_goals try simp (disch := assumption) only [sameStore]
          all_goals try
            run_tac do unless (← getMainTarget).isAppOf ``LT.lt do failure
            split <;> first | assumption | (apply bounds.2; assumption) | exact Nat.mod_lt _ (by decide)
          all_goals $denials:tactic
          all_goals try finish_events)))

end Hence.IR.Auto.Batch.PairWrites
