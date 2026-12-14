import Message
import TokenState

/-! ERC-20 messages in a multi-account world. Selection and thresholds are
    fixed before choosing gas. Failure restores the message-entry journal. -/
namespace FormalEVM.Bridge.ERC20
open FormalEVM.EVM
open FormalEVM.Token
open FormalEVM.Bridge.Slots
open Slots.Token.Runtime (rt)
open Slots.Message
open Ethereum (UInt256 State)

def AtBudget (q : Request) (schedule : Nat → Storage.Outcome) : Prop :=
  ∀ g : UInt256, Settles {q with gas := g} rt (schedule g.toNat)

inductive Delivery (q : Request) (keys : Scope) (s : DSL.State) (ty : DSL.Ty) :
    DSL.Outcome → DSL.State → Prop where
  | commit {v : Nat} {trace : List DSL.Effect} {next : DSL.State}
      {data : Bytes} {post : Storage.State} {cost need : Nat}
      (encoded : ReturnData ty v data)
      (logs : Trace (env (q.start rt)) (project (q.start rt)) trace post.logs)
      (rep : Represents keys post next)
      (keeps : Preserves (Pure.input (q.start rt)) (env (q.start rt)) (project (q.start rt)) post)
      (enough : cost ≤ need)
      (check : AtBudget q (fun budget => if budget < need then (.exception,project (q.start rt))
        else (.done false data (budget-cost), post))) :
      Delivery q keys s ty ⟨.success v,trace⟩ next
  | revert {failure : DSL.Failure} {data : Bytes} {cost need : Nat}
      (wire : ErrorData failure data) (enough : cost ≤ need)
      (check : AtBudget q (fun budget => if budget < need then (.exception,project (q.start rt))
        else (.done true data (budget-cost), project (q.start rt)))) :
      Delivery q keys s ty ⟨.failure failure,[]⟩ s
  | readonly (static : q.perm = false)
      (check : AtBudget q (fun _ => (.exception,project (q.start rt)))) :
      Delivery q keys s ty ⟨.failure .staticViolation,[]⟩ s

variable {q : Request}

private theorem liftSchedule (h : Pure.Installed q.accounts q.target rt)
    (small : q.raw.data.toList.length < modulus) {schedule : Nat → Storage.Outcome}
    (exec : Executes rt (Pure.input (q.start rt)) (env (q.start rt))
      (project (q.start rt)) schedule) : AtBudget q schedule := by
  intro g
  obtain ⟨a,found,_⟩ := h.found
  have entry := Request.entry (q := {q with gas := g}) small rt
  apply transport (q := {q with gas := g}) h
  exact exec _ entry rfl rfl (projected ⟨a,found⟩) _ (Nat.lt_succ_self _)

def ClassifiedMessage (q : Request) (keys : Scope) (z : DSL.State) : Prop :=
  let s := q.start rt
  let i := Pure.input s
  ((∀ m, ¬ Decodes m i) ∧ ∃ cost,
      AtBudget q (fun budget => ((Bill.mk cost true []).settle budget,project s))) ∨
    (∃ m, Decodes m i ∧ (∀ other, Decodes other i → m = other) ∧
      ∃ out next, (∀ a b, Admits m i (env s) z a b ↔ a = out ∧ b = next) ∧
        DSL.Examples.Token.Reachable next ∧ Delivery q keys z (method m).output out next)

/-- All nine methods and unknown/malformed requests under the same layout
    hypotheses as the single-token theorem. Uses the actually installed
    nested code and source, not an abstract reply from the callee. -/
theorem message (h : Pure.Installed q.accounts q.target rt)
    (small : q.raw.data.toList.length < modulus)
    (keys : Scope) (z : DSL.State) (valid : DSL.Examples.Token.Reachable z)
    (state : Resident keys (q.start rt) z)
    (layout : ∀ m, Decodes m (Pure.input (q.start rt)) →
        Covers keys (Pure.input (q.start rt)) (env (q.start rt)) m) :
    ClassifiedMessage q keys z := by
  have represented : Represents keys (project (q.start rt)) z := state.2
  rcases classified keys _ _ _ z valid q.source.isLt represented layout with
    ⟨miss,cost,run⟩ | ⟨m,ok,unique,out,next,spec,r⟩
  · exact .inl ⟨miss,cost,liftSchedule h small run⟩
  · refine .inr ⟨m,ok,unique,out,next,spec,.call valid ((spec out next).mpr ⟨rfl,rfl⟩),?_⟩
    cases r with
    | commit encoded logs rep keeps enough run =>
      exact .commit encoded logs rep keeps enough (liftSchedule h small run)
    | revert wire enough run => exact .revert wire enough (liftSchedule h small run)
    | readonly static run =>
      exact .readonly (by simpa [env,Request.start,Request.environment] using static)
        (liftSchedule h small run)

end FormalEVM.Bridge.ERC20
