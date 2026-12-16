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

namespace Branch
variable {α β : Type} [DecidableEq β]
abbrev Arm (β : Type) := β × List FuelStep
def cost (before : FuelStep → Nat → Nat) (xs : List FuelStep) := xs.foldr before 0
def schedule (xs : List FuelStep) := xs.filter fun
  | .localPath .. => false
  | _ => true

/-- Select a real suffix of maximum entry budget. All branches
    must agree on the response guards and ABI sequence. The selected cost
    starts at zero after the final return, as in readEstimate and moveEstimate. -/
def highest (before : FuelStep → Nat → Nat) (plan : α → Option (Arm β)) : List α → Option (Arm β)
  | [] => none
  | [x] => plan x
  | x::y::ys => do
    let a ← plan x
    let b ← highest before plan (y::ys)
    if a.1 = b.1 ∧ schedule a.2 = schedule b.2 then
      return (a.1, if cost before a.2 ≤ cost before b.2 then b.2 else a.2)
    else none

theorem highest_at {before : FuelStep → Nat → Nat} {plan : α → Option (Arm β)} {edges : List α} {ret : β}
    {steps : List FuelStep} {e : α} (ok : highest before plan edges = some (ret, steps))
    (mem : e ∈ edges) : ∃ actual, plan e = some (ret, actual) ∧ cost before actual ≤ cost before steps := by
  induction edges generalizing ret steps with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil =>
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨steps, by simpa [highest] using ok, Nat.le_refl _⟩
    | cons y ys =>
      simp only [highest, bind, pure, Option.bind_eq_some_iff] at ok
      obtain ⟨⟨a,l⟩,one,⟨b,r⟩,more,ok⟩ := ok
      split at ok <;> try contradiction
      next eq =>
        have same : a = b := eq.1
        subst b
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
        rcases List.mem_cons.mp mem with rfl | tail
        · refine ⟨l,one,?_⟩
          split
          · assumption
          · exact Nat.le_refl _
        · obtain ⟨actual,branch,le⟩ := ih more tail
          refine ⟨actual,branch, Nat.le_trans le ?_⟩
          split
          · exact Nat.le_refl _
          · exact Nat.le_of_not_ge (by assumption)

theorem forkPlan_at {before : FuelStep → Nat → Nat} {edges : List α} {parse : α → Option (β × α)}
    {suffix : α → Option (List FuelStep)} {edge : α} {ret : β} {steps : List FuelStep}
    (ok : highest before (planAfter parse suffix) edges = some (ret, steps)) (mem : edge ∈ edges) :
    ∃ more actual, parse edge = some (ret, more) ∧ suffix more = some actual ∧
      actual.foldr before 0 ≤ steps.foldr before 0 := by
  obtain ⟨actual,one,le⟩ := highest_at ok mem
  obtain ⟨more,h,k⟩ := planAfter_eq one
  exact ⟨more,actual,h,k,le⟩

end Branch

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
