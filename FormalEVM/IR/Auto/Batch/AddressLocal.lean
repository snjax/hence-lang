import FormalEVM.IR.Auto.Batch.AddressReplay
import FormalEVM.IR.Auto.HeaderUpdates
import FormalEVM.DSL.Fixed.Transfer

namespace FormalEVM.IR.Auto.Batch.AddressTail
open FrameProof Lean Elab Tactic

theorem keyOf (k a : Nat) (h : k ≤ 0xffffffffffffffffffffffff0000000000000000000000000000000000000000)
    (w : a < 2^160) : (k + a) % 2^256 = k + a := by
  apply Nat.mod_eq_of_lt
  omega

theorem overwrite (f : Nat → Nat) (x a b : Nat) : assign (assign f x a) x b = assign f x b := by
  funext y
  by_cases e : y = x <;> simp [assign,e]

theorem observe (f : Nat → Nat) (x y v : Nat) :
    assign f x v y = if y = x then v else f y := rfl

/-- Resolve the credit against the result of the debit. The coincidence
    split belongs to symbolic replay and emits no comparison at runtime.
    The ordinary scalar proof remains the first choice for other methods. -/
elab "replay_address_updates " store:ident " with " events:ident " using " "[" extra:ident,* "]" : tactic =>
    withMainContext do
  let es ← elabTerm events none
  let rules := #[store, events] ++ (← Update.eventRules es) ++ extra.getElems
  let typed := (← instantiateMVars (← getMainTarget)).find? (·.isAppOfArity ``Eventful.WithReply 3)
  let (reduce, expected) := if typed.isSome then
    (mkIdent ``Update.symbolicReply, mkIdent ``Update.replyExpectation)
    else (mkIdent ``symbolic, mkIdent ``expectation)
  evalTactic (← `(tactic|
    replay_ready_with [$[$rules:ident],*, limits, store, index, indexR, keyOf, observe,
        DSL.Fixed.transferUnits, DSL.Fixed.Normalize.liftBind, DSL.Fixed.Normalize.bindAssoc,
        DSL.Fixed.ackAction, WidthGuard.acknowledges, Update.replyResult]
      ($reduce:ident, $expected:ident)
      finish w f =>
        first
        | (finish_events; done)
        | repeat' first | apply And.intro | intro
          all_goals by_cases same : w 4 = f.sender.val
          all_goals try simp_all only [↓reduceIte, DSL.Fixed.Normalize.liftNone, DSL.Fixed.Normalize.liftSome,
            DSL.Fixed.Flow.bind, Eventful.succeeded, Update.replyResult, $[$rules:ident],*]
          all_goals try normalize_events [overwrite, assign, $[$rules:ident],*]
          all_goals try split <;> omega
          all_goals try grind only
          all_goals try finish_events))

end FormalEVM.IR.Auto.Batch.AddressTail
