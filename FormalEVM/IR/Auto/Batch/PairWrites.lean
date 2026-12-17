import FormalEVM.IR.Auto.Batch.AccountWrites
import FormalEVM.IR.Auto.Batch.AddressLocal

/-! Local actions over a scalar/balance prefix and a disjoint binary table.
Replay relates the entire logical table and the exact physical write. A
delegated debit needs only its input cell. No global hash axiom is used. -/
namespace FormalEVM.IR.Auto.Batch.PairWrites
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

def Linked (events : List Event) (encode : σ → List Nat) (pairs : σ → Nat → Nat → Nat)
    (c : Bytes) (p : Bucket.Plan) (d : Endpoint σ) (guarded : Bool := true) :=
  WidthGuard.LinkedHeaderFor c p (premise encode pairs d) (after events encode pairs) d guarded

def Implements (events : List Event) (encode : σ → List Nat) (pairs : σ → Nat → Nat → Nat)
    (d : Endpoint σ) :=
  WidthGuard.ImplementsFor (premise encode pairs d) (after events encode pairs) d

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
    entry scan wire count paths model (fun h m s id ok imp => WidthGuard.linkHeaderFor h m s id ok imp)).2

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

end FormalEVM.IR.Auto.Batch.PairWrites

namespace FormalEVM.IR.Auto.Batch.PairWrites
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

theorem finiteBound {x n : Nat} (h : n < EVM.modulus) : finiteDebit x n < EVM.modulus := by
  unfold finiteDebit
  split
  · decide
  exact h

open Lean Meta Elab Tactic in
elab "generalize_pair " h:ident " from " fits:ident " with " l:ident : tactic => withMainContext do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity ``FrameProof.Flow.eval 9 do throwError "expected account flow"
  let #[_,i,e,time,s,post,flow,_,_] := target.getAppArgs | throwError "expected account flow"
  unless post.consumeMData.isAppOfArity ``after 9 do throwError "expected account postcondition"
  let #[ty,events,cols,pairs,d,a,ctx,_,_] := post.consumeMData.getAppArgs | throwError "expected accounts post"
  let valid ← getFVarId h
  let k := mkAppN (mkConst ``symbolic) #[ty,pairs,events,cols,d,a,ctx,i,s,e,time,flow,mkFVar valid,mkFVar (← getFVarId fits),mkFVar (← getFVarId l)]
  let .forallE _ premise _ _ ← inferType k | throwError "expected continuation"
  let sol ← mkFreshExprSyntheticOpaqueMVar premise
  goal.assign (mkApp k sol)
  replaceMainGoal [sol.mvarId!]

elab "replay_pair_updates " store:ident " with " events:ident " using " "[" extra:ident,* "]" : tactic =>
    withMainContext do
  let es ← elabTerm events none
  let rules := #[store, events] ++ (← Update.eventRules es) ++ extra.getElems
  -- A reversed pair must fail at the key equality. Avoid normalizing an
  -- open Keccak permutation while looking for a definitional match.
  let unfoldKey : Meta.Config → ConstantInfo → CoreM Bool := fun cfg info =>
    if cfg.transparency == .default && (info.name == ``EVM.keccak || info.name == ``LP.limit)
    then pure false else Meta.canUnfoldDefault cfg info
  Meta.withCanUnfoldPred unfoldKey do
    evalTactic (← `(tactic|
    (repeat
      apply addWrite
      · constructor
        · check_widths [ackAction]
        intro j f a s ready valid
        have fits := ready.1.1
        have bounds := ready.1.2
        have senderWidth := f.sender.isLt
        have key := ready.2 valid
        generalize_pair valid from fits with key
        intro w bound accepted atPair
        unfold expected Endpoint.admit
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
        clear ready fits atPair valid key
        focus
          normalize_event_steps (false, false) [ackAction, WidthGuard.acknowledges, Field.decode, Atom.decode,
            List.range_succ, Arithmetic.eval, DSL.Checked.Bin.eval, Normalize.liftNone,
            Normalize.liftSome, arguments, result, effect, cell, Accounts.spends,
            asKey, literalKey, reducedKey, skipAbove, below, finiteBound, MemoryPath.eval, MemoryPath.evalBranch,
            AddressTail.limits, AddressTail.store,
            AddressTail.index, AddressTail.indexR, AddressTail.keyOf, AddressTail.observe, storeAbove, readAbove, transferUnits,
            Normalize.liftBind, Normalize.bindAssoc, Accounts.liftedFailure, $[$rules:ident],*]
          repeat' first | apply And.intro | intro
          all_goals try simp (disch := assumption) only [waived, charged, noDebit,
            Normalize.liftSome, DSL.Fixed.Flow.bind, sameStore]
          all_goals try normalize_debit
          all_goals try simp_all only [↓reduceIte, Normalize.liftNone, Normalize.liftSome,
            DSL.Fixed.Flow.bind, true_and, EVM.modulus]
          all_goals try normalize_noop
          all_goals try normalize_event_steps (true, false) [Normalize.bindAssoc, Accounts.liftedFailure,
            Normalize.liftNone, Normalize.liftSome, assign, $[$rules:ident],*]
          all_goals try simp (disch := assumption) only [sameStore]
          all_goals try
            run_tac do unless (← getMainTarget).isAppOf ``LT.lt do failure
            split <;> first | assumption | (apply bounds.2; assumption) | exact Nat.mod_lt _ (by decide)
          all_goals try finish_events
     exact True.intro)))

end FormalEVM.IR.Auto.Batch.PairWrites
