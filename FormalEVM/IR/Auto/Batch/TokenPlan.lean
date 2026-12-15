import FormalEVM.IR.Auto.Batch.TokenMoveBudget

/-! Executable backwards pricing of a successful ERC-20 call path.
Local segments carry an upper bound on consumption and one on minimum
gas. A price is only a hint until the corresponding payment is proved
with the rules in TokenBudget, TokenMoveBudget and Remote.Reserve. -/
namespace FormalEVM.IR.Auto.Batch.Timed.Calls
open World.Execution DSL.Fixed FrameProof

inductive FuelStep where
  | localPath (cost need : Nat)
  | read (method : Header) (ret : StaticRead.Resume)
  | move (method : Header) (mode : AbiCall.Ack)

/-- Match the full ABI, not just its arity. In particular, the token's
verified approve endpoint has no transfer funding certificate. -/
def FuelStep.valid : FuelStep → Bool
  | .localPath _ _ => true
  | .read h _ => h.view && TokenPeer.supports [h]
  | .move h _ => decide (h = TokenPeer.interface .transfer ∨ h = TokenPeer.interface .transferFrom)

/-- These are the same terms as the bounds in the proof rules. -/
def FuelStep.before : FuelStep → Nat → Nat
  | .localPath cost need => Remote.Reserve.localCost cost need
  | .read h ret => queryBudget h ret
  | .move _ mode => moveBudget mode

def estimate (steps : List FuelStep) (tail : Nat := 0) : Option Nat :=
  if steps.all FuelStep.valid then some (steps.foldr FuelStep.before tail) else none

theorem estimate_append (a b : List FuelStep) (tail : Nat) :
    estimate (a ++ b) tail = (estimate b tail).bind (fun n => estimate a n) := by
  simp only [estimate, List.all_append, List.foldr_append]
  cases a.all FuelStep.valid <;> cases b.all FuelStep.valid <;> rfl

/-- The price becomes an all-budgets guarantee only when a proof for the
actual payment discharges every step, including the local path bounds. -/
theorem estimate_runs {steps : List FuelStep} {tail price : Nat}
    {pay : Remote.Payment} {Q : Outcome → Prop}
    (computed : estimate steps tail = some price)
    (proof : Remote.Reserve.Runs pay (steps.foldr FuelStep.before tail) Q) :
    Remote.Reserve.Runs pay price Q := by
  unfold estimate at computed
  split at computed
  · exact Option.some.inj computed ▸ proof
  · contradiction

end FormalEVM.IR.Auto.Batch.Timed.Calls
