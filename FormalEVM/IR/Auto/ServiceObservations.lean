import FormalEVM.IR.Auto.ServiceQuoteRevert

/-! Extract the observation list from a metered continuation independently
    of its exit. Local price computation and gas checks cannot change the
    child tree even if the parent runs out of gas after receiving a reply. -/
namespace FormalEVM.IR.Auto
open World World.Execution ServiceReplay

namespace Observations

variable {j s : State} {o : Outcome} {pc : Process} {n : Nat} {e : Exit}

theorem rejected (path : Gate.rejected j pc n = some o) :
    o.observed = pc.observations := by
  unfold Gate.rejected at path
  split at path <;> cases path <;> rfl

theorem returned (path : Gate.finalResult j pc n s e = some o) :
    o.observed = pc.observations := by
  unfold Gate.finalResult at path
  split at path <;> cases path <;> rfl

/-- Trace local branches until the next effect. Stop at unknown operations
    so that a newly introduced call cannot be silently skipped. -/
macro "follow_observations " step:ident : tactic =>
  `(tactic|
    (repeat' first
      | (payment_op $step is Gate.rejected; rw [Observations.rejected $step]; rfl)
      | (payment_op $step is Gate.finalResult; rw [Observations.returned $step]; rfl)
      | (payment_op $step is some; cases $step:ident; first | rfl | exact Gate.refusal_empty _ _)
      | (payment_op $step is ite; split at $step:ident)))

end Observations

namespace ServiceQuotes
open Market QuoteReplay ServiceReserveHistory
set_option maxRecDepth 16000
set_option maxHeartbeats 500000
attribute [local irreducible] run Gate.rejected Gate.finalResult assessment priced EVM.read prefixFee Pure.input
variable {j : State} {f : Frame} {p : Process} {o : Outcome} {plan : Bucket.Plan}
  {token : Address} {r : Route} {pc reply exit x reject : Nat}

/-- Either no child was launched, or the exact subtree of a static read
    survives the entire continuation. No assumption on the returned word. -/
theorem assessment_observed
    (eq : assessment j p token r x reply exit reject = some o) :
    o.observed = p.observations ∨ ∃ a,
      run (Query.entry p token) (Query.child p token) = some a ∧
      o.observed = p.observations ++ subtree p token a := by
  unfold assessment at eq
  dsimp only at eq
  repeat' first
    | (payment_op eq is Option.bind
       obtain ⟨a,ran,eq⟩ := Option.bind_eq_some_iff.mp eq
       refine .inr ⟨a,ran,?_⟩
       split at eq <;> follow_observations eq
       unfold priced at eq
       dsimp only at eq
       split at eq <;> follow_observations eq)
    | (payment_op eq is ite; split at eq)
    | (left; follow_observations eq; done)

theorem receipt_protected
    (eq : receipt j f plan token r pc reply exit = some o) :
    Protection.snapshot.holds j f.owner o.observed := by
  unfold receipt at eq
  have finish (empty : o.observed = []) : Protection.snapshot.holds j f.owner o.observed := by
    rw [empty]
    exact Protection.noCalls _ _ _
  repeat' first
    | (payment_op eq is ite; split at eq)
    | (apply finish; follow_observations eq; done)
  rcases assessment_observed eq with empty | ⟨a,ran,obs⟩
  · exact finish empty
  let q := asking j f plan r pc reply
  change o.observed = [] ++ subtree q token a at obs
  rw [obs,List.nil_append,← List.append_nil (subtree q token a)]
  exact ⟨_,_,SnapshotReads.child ran (Query.snapshot ran) (match_decoded_query q token a) .nil⟩

end ServiceQuotes
end FormalEVM.IR.Auto
