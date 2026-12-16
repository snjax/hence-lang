import FormalEVM.IR.Auto.Batch.TokenMoveBudget

/-! Executable backwards pricing of a successful ERC-20 call path.
Local segments carry an upper bound on consumption and one on minimum
gas. A price is only a hint until the corresponding payment is proved
with the rules in TokenBudget, TokenMoveBudget and Remote.Reserve. -/
namespace FormalEVM.IR.Auto.Batch.Timed.Calls
open World.Execution DSL.Fixed FrameProof

deriving instance DecidableEq for StaticRead.Resume

inductive FuelStep where
  | localPath (cost need : Nat)
  | read (method : Header) (ret : StaticRead.Resume)
  | move (method : Header) (mode : AbiCall.Ack)
  deriving DecidableEq

/-- Infer one remaining plan when every non-reverting boundary admits it.
    Distinct traces, local paths or return sites are never identified by PC.
    The local bound already takes the maximum over the incoming branches. -/
def commonPlan {α β : Type} [DecidableEq β] (edges : List α) (plan : α → Option β) : Option β :=
  match edges with
  | [] => none
  | first::rest => do
    let answer ← plan first
    if rest.all (fun edge => decide (plan edge = some answer)) then some answer else none

theorem commonPlan_at {α β : Type} [DecidableEq β] {edges : List α} {plan : α → Option β}
    {answer : β} {edge : α} (ok : commonPlan edges plan = some answer) (mem : edge ∈ edges) :
    plan edge = some answer := by
  cases edges with
  | nil => contradiction
  | cons first rest =>
    simp only [commonPlan, bind, Option.bind_eq_some_iff] at ok
    obtain ⟨a,firstEq,ok⟩ := ok
    split at ok <;> try contradiction
    rename_i all
    cases Option.some.inj ok
    rcases List.mem_cons.mp mem with rfl | tail
    · exact firstEq
    · exact of_decide_eq_true (List.all_eq_true.mp all edge tail)

/-- Keep the response guard together with its checked suffix. -/
def planAfter {α β : Type} (parse : α → Option (β × α))
    (suffix : α → Option (List FuelStep)) (edge : α) : Option (β × List FuelStep) := do
  let part ← parse edge
  let steps ← suffix part.2
  return (part.1, steps)

theorem planAfter_eq {α β : Type} {parse : α → Option (β × α)}
    {suffix : α → Option (List FuelStep)} {edge : α} {ret : β} {steps : List FuelStep}
    (ok : planAfter parse suffix edge = some (ret, steps)) :
    ∃ more, parse edge = some (ret,more) ∧ suffix more = some steps := by
  simp only [planAfter,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨a,b⟩,h,v,hv,h1,h2⟩ := ok
  change a = ret at h1
  subst a v
  exact ⟨b,h,hv⟩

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
