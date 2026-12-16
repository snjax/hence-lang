import Lean.Elab.Tactic.ElabTerm
import FormalEVM.IR.Auto.Batch.AddressInit
import FormalEVM.DSL.Fixed.Normalize

/-! Replay compiler-proposed storage writes against the original fixed-ABI
    constructor. The duration stays symbolic while checking admission,
    overflow and the final slots. No scalar or vector input is sampled. -/
namespace FormalEVM.IR.Auto.Batch.Timed
open EVM World.Execution.Creation DSL.Fixed

def expand : Nat → List Nat → List Nat
  | 0, _ => []
  | n+1, xs => xs.headD 0 :: expand n xs.tail

theorem expand_eq {xs : List Nat} {n : Nat} (h : xs.length = n) : expand n xs = xs := by
  subst n
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [expand,ih]

theorem empty_clean : clean [] [] = true := rfl

theorem byResult {σ : Type} {p : Plan} {ctor : DSL.Fixed.Constructor σ}
    {encode : σ → List Nat} {inv : σ → Prop}
    (h : ∀ (r : World.Execution.Creation.Request) (xs : List Nat) (out : Flow σ),
      invoke ctor r (expand p.types.length xs) = out →
      if admits p r (expand p.types.length xs) then
        ∃ a, out = .done a ∧ Exact (encode a) (state p r (expand p.types.length xs)) ∧
          (state p r (expand p.types.length xs)).Valid ∧ inv a
      else out = .fail) : Meaning p ctor encode inv := by
  intro r xs len
  have hit := h r xs _ rfl
  rwa [expand_eq len] at hit

theorem bindIf {α β : Type} (p : Prop) [Decidable p] (x y : Flow α) (k : α → Flow β) :
    Flow.bind (if p then x else y) k = if p then Flow.bind x k else Flow.bind y k := by
  split <;> rfl

theorem liftIf {α : Type} (p : Prop) [Decidable p] (x y : Option α) :
    (liftM (if p then x else y) : Flow α) = if p then liftM x else liftM y := by
  split <;> rfl

theorem nested {α : Type} (p q : Prop) [Decidable p] [Decidable q] (x : Flow α) :
    (if p then (if q then x else Flow.fail) else Flow.fail) =
    (if p ∧ q then x else Flow.fail) := by by_cases h : p <;> simp [h]

def retime (p : Plan) (d : Nat) : Plan := {p with delay := d}

theorem arbitraryDelay {σ : Type} {p : Plan} {ctor : DSL.Fixed.Constructor σ}
    {encode : σ → List Nat} {inv : σ → Prop} {d : Nat}
    (h : ∀ k : Nat, d = k → Meaning (retime p k) ctor encode inv)
    (same : p.delay = d) : Meaning p ctor encode inv := by
  subst d
  exact h p.delay rfl

theorem guardBind {α : Type} (p : Prop) [Decidable p] (k : Unit → Flow α) :
    Flow.bind (DSL.Fixed.require p) k = if p then k () else Flow.fail := by
  unfold DSL.Fixed.require
  split <;> rfl

/- Extract a closed duration before reducing any additions involving a symbolic
    timestamp. The generalization checks the duration against the plan. -/
open Lean Elab Meta Tactic in
elab "abstract_duration" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let some x := target.find? (fun e => e.isAppOfArity ``DSL.Checked.add 2 &&
        !e.appArg!.hasLooseBVars && !e.appArg!.hasFVar)
    | throwError "expected a checked addition with a closed duration"
  let d ← Term.exprToSyntax x.appArg!
  evalTactic (← `(tactic|
    (refine arbitraryDelay (d := $d) ?_ (by rfl)
     intro delay eqn
     rw [eqn]
     clear eqn)))

/-- Infer the checked prefix from the *result* of the DSL action. In particular
    the generator cannot give an artificially short prefix to hide a write. -/
theorem succeedEncoded {σ : Type} {p : Plan} {r : World.Execution.Creation.Request} {args : List Nat}
    {encode : σ → List Nat} {inv : σ → Prop} {a : σ}
    (bound : (p.credit.isNone && p.keys.all (· < (encode a).length)) = true)
    (slots : (List.range (encode a).length).map (state p r args).current = encode a)
    (lim : ∀ x ∈ encode a, x < modulus) (good : inv a) :
    ∃ b, Flow.done a = Flow.done b ∧ Exact (encode b) (state p r args) ∧
        (state p r args).Valid ∧ inv b :=
  let h := exactOf bound slots
  ⟨a,rfl,h,h.valid lim,good⟩

macro "replay_constructor_via " plan:ident ", " ctor:ident ", " slots:ident
    " with " "[" rules:ident,* "]" proof:tactic " finish " close:tacticSeq : tactic =>
  `(tactic| (
    unfold $ctor:ident
    try abstract_duration
    dsimp only [retime, $plan:ident]
    apply byResult
    intro r args out e
    simp only [List.length_cons, List.length_nil, expand] at e ⊢
    dsimp only [invoke, boot, applyArgs] at e
    try simp only [Bind.bind, Pure.pure, guardBind] at e
    simp only [accepts, Atom.accepts, Field.layout, List.flatMap_cons, List.flatMap_nil,
      List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, Bool.and_eq_true,
      decide_eq_true_eq, and_true, List.length_cons, List.length_nil, List.drop_succ_cons,
      List.drop_zero, List.headD_cons, Vector.getElem_ofFn, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Field.decode, Atom.decode,
      DSL.Checked.add, $[$rules:ident],*] at e
    simp only [admits, modulus, Bool.and_eq_true, decide_eq_true_eq]
    simp only [clean_cons, empty_clean, DSL.Ty.fits, Nonzero.clean, Distinct.clean,
      Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, bne_iff_ne, and_true]
    try simp only [Bind.bind, Pure.pure, guardBind, bindIf, liftIf, Normalize.liftSome, Normalize.liftNone,
      Normalize.done, Normalize.failed, nested, and_assoc, true_and, and_true, ↓reduceIte] at e
    try simp only [and_assoc, true_and, and_true, Nat.add_zero, Fin.isLt, ↓reduceIte] at e ⊢
    -- Scalar decoders may survive inside the Decidable instance after simp.
    repeat erw [nested] at e
    try simp only [and_assoc] at e
    have senderBound := r.sender.isLt
    try split
    all_goals try
      rename_i test
      first
      | rw [ite_eq_left test] at e
      | rw [ite_eq_right test] at e; exact e.symm
      -- Pair probes canonicalize operands and order. The DSL can reverse
      -- either, including by interleaving comparisons with nonzero checks.
      | split at e <;> try solve | exact e.symm | (exfalso; grind only)
    · rw [← e]
      $proof:tactic
      · simp only [$slots:ident, $[$rules:ident],*, List.forall_mem_cons, List.not_mem_nil,
            false_implies, forall_const, and_true, Bool.false_eq_true, ↓reduceIte, modulus]
        repeat' first | apply And.intro | assumption | omega
      · try simp only [$[$rules:ident],*]
        try simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
          List.range_succ, List.range_zero, List.cons_append, List.nil_append,
          Atom.accepts, and_true, true_and, not_true, implies_true, Option.getD,
          decide_eq_true_eq, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, ne_eq]
        repeat' first | apply And.intro | assumption | exact True.intro | intro h
        all_goals ($close:tacticSeq)))

macro "replay_constructor_core " plan:ident ", " ctor:ident ", " slots:ident
    " with " "[" rules:ident,* "]" " finish " close:tacticSeq : tactic =>
  `(tactic| replay_constructor_via $plan, $ctor, $slots with [$rules,*] (refine succeedEncoded rfl rfl ?_ ?_) finish $close:tacticSeq)

macro "replay_constructor " plan:ident ", " ctor:ident ", " slots:ident
    " with " "[" rules:ident,* "]" : tactic =>
  `(tactic| replay_constructor_core $plan, $ctor, $slots with [$rules,*] finish omega)

/- Read the proposed plan and the source declarations from the goal.
    The invariant is included among the simplification rules automatically. -/
open Lean Elab Tactic in
private def verifyConstructor (cached : Option Ident) (book : Option (Ident × Ident))
    (rules : Array Ident) (close : TSyntax ``Lean.Parser.Tactic.tacticSeq) : TacticM Unit :=
  withMainContext do
    let goal ← instantiateMVars (← getMainTarget)
    unless goal.isAppOfArity ``Verified 7 do throwError "expected Timed.Verified"
    let args := goal.getAppArgs
    let decl (i : Nat) : TacticM Ident := do
      let some name := args[i]!.constName? | throwError "expected a named declaration in {args[i]!}"
      pure (mkIdent (Name.append `_root_ name))
    let plan ← decl 3
    let ctor ← decl 4
    let slots ← decl 5
    let inv ← decl 6
    if let some proof := cached then
      evalTactic (← `(tactic| refine ⟨($proof:ident).1, ($proof:ident).2, by decide +kernel, ?_⟩))
    else
      evalTactic (← `(tactic| refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩))
    let simpRules := #[inv] ++ rules
    let replay ← if let some (fields, balances) := book then do
        `(tactic| (refine AddressTail.succeedCredited $fields $balances rfl rfl rfl rfl ?_ ?_))
      else
        `(tactic| (refine succeedEncoded rfl rfl ?_ ?_))
    evalTactic (← `(tactic| replay_constructor_via $plan:ident, $ctor:ident, $slots:ident with [$simpRules:ident,*] $replay:tactic finish $close:tacticSeq))

elab "verify_constructor_core" " with_credit " fields:ident ", " balances:ident
    " with " "[" rules:ident,* "]" " finish " close:tacticSeq : tactic =>
  verifyConstructor none (some (fields, balances)) rules.getElems close

elab "verify_constructor_core" cached:(" using " ident)? " with " "[" rules:ident,* "]"
    " finish " close:tacticSeq : tactic =>
  verifyConstructor (cached.map fun h => ⟨h.raw[1]⟩) none rules.getElems close

macro "verify_constructor" " using " proof:ident " with " "[" rules:ident,* "]" : tactic =>
  `(tactic| verify_constructor_core using $proof with [$rules,*] finish omega)

macro "verify_constructor" " with " "[" rules:ident,* "]" : tactic =>
  `(tactic| verify_constructor_core with [$rules,*] finish omega)

end FormalEVM.IR.Auto.Batch.Timed
