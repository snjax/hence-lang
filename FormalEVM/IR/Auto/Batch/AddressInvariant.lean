import FormalEVM.DSL.Fixed.Balances
import FormalEVM.IR.Auto.Batch.AddressTail
import FormalEVM.IR.Auto.Batch.AccountConservation
import FormalEVM.IR.Auto.Batch.Invariant

/-! Check the entire declared API, including every possible external reply.
    Conservation follows from the same resizing rule as the account backend.
    Word bounds are independent of conservation and include private slots. -/
namespace FormalEVM.IR.Auto.Batch.AddressTail
open DSL.Fixed EVM Lean Elab Tactic

theorem issued {owner supply : Nat} (h : owner < 2^160) :
    sumsTo (fun k => if k = owner then supply else 0) supply :=
  Accounts.Sum.resize Accounts.Sum.zero h (by simp)

theorem resize {funds : Nat → Nat} {supply owner amount total : Nat}
    (prev : sumsTo funds supply) (width : owner < 2^160)
    (equal : total + funds owner = supply + amount) :
    sumsTo (fun k => if k = owner then amount else funds k) total :=
  Accounts.Sum.resize prev width equal

theorem movement {funds : Nat → Nat} {supply owner dst amount : Nat}
    (prev : sumsTo funds supply) (src : owner < 2^160) (dest : dst < 2^160) :
    Optional (fun f => sumsTo f supply) (transferUnits funds owner dst amount) :=
  Accounts.Sum.transfer prev src dest

/-- A transfer may alias its sender and destination. Let the standard
    checked-arithmetic dataflow infer the two bounds in execution order. -/
theorem moved {funds : Nat → Nat} {owner dst amount : Nat}
    (prev : ∀ k, k < 2^160 → funds k < 2^256) (src : owner < 2^160) :
    Optional (fun f => ∀ k, k < 2^160 → f k < 2^256) (transferUnits funds owner dst amount) := by
  unfold transferUnits
  derive_bounds []
  all_goals simp only [InWord] at *
  all_goals grind only

-- Normalize only the endpoint list. Never unfold an address-sized table.
private def entries {σ} (xs : List (Endpoint σ)) := xs

private def prepare : TacticM Unit := do
  let goal ← instantiateMVars (← getMainTarget)
  unless goal.isAppOfArity ``Stable 3 do throwError "expected a Fixed Stable goal"
  let endpoints ← Inference.elements goal.appArg!
  let ty ← Meta.whnf (← Meta.inferType goal.appArg!)
  let table ← Meta.mkListLit ty.appArg! endpoints.toList
  let ds ← Meta.mkAppM ``entries #[table]
  replaceMainGoal [← (← getMainGoal).change (mkApp goal.appFn! ds)]

/-- Expose each conjunct of the input invariant before deriving a movement.
    Keep sumsTo atomic. Residual arithmetic uses the caller's solver policy. -/
elab "verify_address_invariant " rule:ident " finish " close:tacticSeq : tactic =>
    withMainContext do
  prepare
  evalTactic (← `(tactic| verify_bounds_by entries with
    [$rule:ident, Field.Denote, Atom.Denote] using (
      run_tac liftMetaTactic1 fun g => g.casesAnd
      derive_with [readWord.bound, Optional.exactAdd, Optional.exactSub, Property.exactMul, Property.exactDiv,
        movement (by assumption) (by omega) (by omega)])
    finish (
      repeat' with_reducible apply And.intro
      all_goals first
        | assumption | exact True.intro
        | (apply resize; all_goals first | assumption | ($close:tacticSeq))
        | ($close:tacticSeq))))

/-- allWords splits physical bounds into the finite scalar prefix and a
    single quantified obligation for the symbolic suffix. -/
elab "verify_address_bounds " slots:ident ", " fields:ident ", " balances:ident : tactic =>
    withMainContext do
  prepare
  evalTactic (← `(tactic| verify_bounds_by entries with
    [FrameProof.Words, $slots:ident, $fields:ident, $balances:ident, allWords,
      List.forall_mem_cons, List.not_mem_nil, false_implies, modulus, Field.Denote, Atom.Denote]
    using derive_with [Optional.add, Optional.mul, Optional.exactSub, Optional.div ?_,
      readWord.bound, moved ?_ ?_] finish (
      repeat' apply And.intro
      all_goals first
        | assumption | exact True.intro | omega
        | grind only)))

end FormalEVM.IR.Auto.Batch.AddressTail
