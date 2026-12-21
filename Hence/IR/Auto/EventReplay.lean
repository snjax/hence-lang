import Lean.Util.ForEachExpr
import Lean.Elab.Tactic.Basic
import Hence.IR.Auto.Eventful
import Hence.IR.Auto.GuardArithmetic
import Hence.IR.Auto.ReplayRows

namespace Hence.IR.Auto.FrameProof
open EVM DSL.Fixed
set_option maxHeartbeats 1500000

-- Reduce only the closed signature to a numeral. A leading 1 records
-- the exact UTF-8 length even if the first byte is zero.
private def signatureBytes (event : Event) : Nat :=
  event.canonical.toUTF8.toList.foldl (fun x b => x * 256 + b.toNat) 1

open Lean Meta in
/-- Compute a topic hint in the tactic, avoiding a second kernel reduction
of Keccak. Callers still prove the equality to Eventful.tag by decide +kernel. -/
def Eventful.proposeTag (event : Expr) : MetaM Nat := do
  let packed := mkApp (mkConst ``signatureBytes) event
  let .ok value := Kernel.whnf (← getEnv) (← getLCtx) packed
    | throwError "expected a closed event signature"
  let some n ← getNatValue? value | throwError "expected a constant event signature"
  return EVM.keccak (EVM.write (n.log2 / 8) n)

def Eventful.succeeded {σ : Type} (events : List Event) (encode : σ → List Nat)
    (self : Nat) (s t : Storage.State) : DSL.Fixed.Flow (DSL.Fixed.Result σ) → Prop
  | .done r => r.values = [] ∧ r.logs.all (Eventful.legal events) = true ∧
    t.logs = s.logs ++ r.logs.map (Eventful.encodeLog self) ∧
    t.current = overlay (encode r.state) s.current
  | _ => False

theorem Eventful.accepted {σ : Type} {events : List Event} {encode : σ → List Nat}
    {d : Endpoint σ} {a : σ} {ctx : Context} {i : Input} {s t : Storage.State} :
    Eventful.Agrees events encode d a ctx i s false t ↔
      Eventful.succeeded events encode ctx.self s t (d.admit a ctx (Surface.params d.header i)) := by
  constructor
  · intro h
    obtain ⟨b,ls,eq,ok⟩ := h
    rw [eq]
    exact ⟨rfl,ok⟩
  · unfold Eventful.Agrees
    simp only [Bool.false_eq_true,↓reduceIte]
    cases d.admit a ctx (Surface.params d.header i) <;> try exact False.elim
    next r =>
      obtain ⟨b,vs,ls⟩ := r
      simp only [Eventful.succeeded]
      rintro ⟨rfl,h⟩
      exact ⟨b,ls,rfl,h⟩

open Lean Elab Tactic in
elab "event_accepts" : tactic => do
  let some (_,lhs,_) := (← getMainTarget).eq? | failure
  unless lhs.isAppOf ``DSL.Fixed.accepts do failure

/-- Evaluate only the closed list of types. Calldata and timestamp expressions
are open, so their bounds come from the admission and overflow checks. -/
macro "check_payload" : tactic => `(tactic|
  (event_accepts
   conv => lhs; arg 1; cbv
   simp only [DSL.Fixed.accepts,Atom.accepts,Bool.and_eq_true,decide_eq_true_eq]
   try simp only [EVM.modulus,Nat.reducePow] at *
   first | (simp only [*, true_and, and_true]; done) | omega))

-- An invariant can rewrite a bounded field to a sum. The hypotheses already
-- use the numeric bound, while the goal can still use modulus.
macro "event_arithmetic" : tactic =>
  `(tactic| first | omega | (simp only [EVM.modulus, Nat.reducePow]; omega))

macro "finish_events" : tactic => `(tactic|
  (repeat' first | apply And.intro | intro
   all_goals first | check_payload | decide +kernel | rfl |
    (repeat' first | rfl | apply And.intro | apply Bool.and_eq_true_iff.mpr | apply decide_eq_true | event_arithmetic)))

/-- Explicit definitional steps keep the kernel from replaying long memory traces
    while comparing the arguments of a single congruence proof. -/
macro "normalize_event_steps " "(" ctx:term ", " implicitSteps:term ")" "[" rules:ident,* "]" : tactic => `(tactic|
  simp (config := { contextual := $ctx, implicitDefEqProofs := $implicitSteps, maxSteps := 600000 }) [FrameProof.Flow.eval, WP.Op.exec,
        Emit.eval, Emit.evalFrom, EmitOp.eval, recordLog, Eventful.accepted, Eventful.reverted,
        Eventful.succeeded, Eventful.encodeLog, Eventful.legal, Eventful.select,
        World.Execution.context, Checked.Plain.word, Proof.xor_zero, Proof.flag_zero,
        Storage.State.touch, stored, logs, storeOverlay, cover, Nat.pos_iff_ne_zero, -Nat.not_lt, ← Nat.not_lt, -List.all_eq_true, Log.valid, Atom.accepts, Field.layout,
        Endpoint.admit, action, Header.accepts, Header.layout, DSL.Fixed.accepts,
        applyArgs, DSL.Fixed.require, Bind.bind, Pure.pure, DSL.Fixed.Flow.bind,
        Surface.params, Surface.message, overlay, *, $[$rules:ident],*])

macro "normalize_event_terms " "(" ctx:term ")" "[" rules:ident,* "]" : tactic =>
  `(tactic| normalize_event_steps ($ctx, true) [$[$rules:ident],*])

macro "normalize_events" "[" rules:ident,* "]" : tactic =>
  `(tactic| normalize_event_terms (true) [$[$rules:ident],*])

macro "replay_events" "[" rules:ident,* "]" : tactic => `(tactic|
  (replay_each_endpoint
      intro j f a s ready
      obtain ⟨fits,bounds⟩ := ready
      rw [expand fits]
      try simp only [$[$rules:ident],*] at bounds
      normalize_events [$[$rules:ident],*]
      finish_events))

def arguments (h : Header) (word : Nat → Nat) :=
  (List.range h.layout.length).map fun n => word (4+32*n)

def expectation {σ : Type} (events : List Event) (encode : σ → List Nat)
    (d : Endpoint σ) (a : σ) (ctx : Context) (word : Nat → Nat) (s : Storage.State) : LocalPost :=
  fun rev t =>
    let out := d.admit a ctx (arguments d.header word)
    if rev then t = s ∧ out = .fail else Eventful.succeeded events encode ctx.self s t out

/-- Prove each path over a function of symbolic calldata offsets. Only this
lemma specializes that function to the recursive big-endian EVM reader. -/
theorem symbolic {σ : Type} {events : List Event} {encode : σ → List Nat}
    {d : Endpoint σ} {a : σ} {ctx : Context} {i : Input} {s : Storage.State}
    {e : Storage.Env} {time : Nat} {flow : FrameProof.Flow}
    (valid : WidthGuard.accepted d.header i = true)
    (step : ∀ w : Nat → Nat, d.header.accepts (arguments d.header w) = true →
      flow.eval w i e time s (expectation events encode d a ctx w s) [] s) :
    flow.eval (WP.words i) i e time s (Eventful.Agrees events encode d a ctx i s) [] s := by
  have eq : Eventful.Agrees events encode d a ctx i s =
      expectation events encode d a ctx (WP.words i) s := by
    funext rev t
    apply propext
    cases rev
    · exact Eventful.accepted
    · exact Eventful.reverted
  rw [eq]
  exact step _ valid

/- Record projections and arithmetic may denote literal guard limits. Never
   normalize an open operand or trust the evaluator's proposed numeral. -/
open Lean Elab Meta Tactic in
elab "reduce_guard_limits" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let limits ← IO.mkRef (#[] : Array Expr)
  target.forEach fun e => do
    if e.isAppOfArity ``LE.le 4 || e.isAppOfArity ``LT.lt 4 ||
        e.isAppOfArity ``GE.ge 4 || e.isAppOfArity ``GT.gt 4 then
      for x in #[e.appFn!.appArg!, e.appArg!] do
        if !x.hasLooseBVars && !x.hasFVar && !x.hasMVar then
          limits.modify fun xs => if xs.contains x then xs else xs.push x
  for x in (← limits.get) do
    if (← getGoals).isEmpty then break
    unless ← isDefEq (← inferType x) (mkConst ``Nat) do continue
    if (← getNatValue? x).isSome then continue
    let some n ← getNatValue? (← whnf x) | continue
    let scalar ← Term.exprToSyntax x
    let value := Syntax.mkNumLit (toString n)
    evalTactic (← `(tactic|
      (have same : $scalar = $value := by decide +kernel
       try simp only [same])))

/- Match closed addends to immediates before simplifying the path. Generalize
both sides separately, so the kernel never has to compare an open addition
to its numeral expansion under each branch. Even a wrong hint must provide
a proof of equality, and the generalized path must work for any word. -/
open Lean Elab Meta Tactic in
elab "factor_words" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let found ← IO.mkRef (#[] : Array Expr)
  let pushes ← IO.mkRef (#[] : Array Expr)
  target.forEach fun e => do
    if e.isAppOfArity ``DSL.Checked.add 2 then
      for x in e.getAppArgs do
        if !x.hasLooseBVars && !x.hasFVar then found.modify fun xs => if xs.contains x then xs else xs.push x
    if e.isAppOfArity ``WP.Op.push 2 then pushes.modify (·.push e.appArg!)
  for x in (← found.get) do
    for lit in (← pushes.get) do
      let some n ← getNatValue? lit | continue
      if n < 256 || n ≥ 2^256 || !(← isDefEq x lit) then continue
      let scalar ← Term.exprToSyntax x
      let value := Syntax.mkNumLit (toString n)
      if (← getNatValue? x).isSome then
        evalTactic (← `(tactic|
          (have bound : $value < 2^256 := by decide
           generalize $value = k at bound ⊢)))
      else
        evalTactic (← `(tactic|
          (have bound : $value < 2^256 := by decide
           have same : $scalar = $value := by decide
           generalize $value = k at bound same ⊢
           generalize $scalar = y at same ⊢
           subst y)))
      break

/-- Pair fixed-width calldata checks with rollback, storage and events for every
method. No source-specific sequence of branches or program counters is supplied. -/
macro "replay_guarded" "[" rules:ident,* "]" : tactic => `(tactic|
  (replay_each_endpoint
      factor_words
      reduce_guard_limits
      constructor
      · check_widths []
      intro j f a s fits input
      apply symbolic input
      intro w accepted
      -- Discharge admission before contextual rewrites such as signer = caller
      -- substitute a different term for a word with a known ABI bound.
      unfold expectation Endpoint.admit
      simp only [accepted,↓reduceIte]
      rw [expand fits]
      simp [action,Header.accepts,Header.layout,Field.layout,
        arguments,DSL.Fixed.accepts,Atom.accepts,List.range_succ] at accepted
      as_aux_lemma =>
        normalize_events [Field.decode,Atom.decode,List.range_succ,
          carry,unwrapped,timeBound,checkedAdd,guardThenFail,arguments,accepted,$[$rules:ident],*]
        finish_events
        replay_complete))

end Hence.IR.Auto.FrameProof
