import FormalEVM.IR.Auto.Batch.ProjectGate
import FormalEVM.IR.Auto.Batch.PairRelayStep
import FormalEVM.IR.Auto.Batch.PairRelayAdmin
import FormalEVM.IR.Auto.Batch.PairProxyReturns
import FormalEVM.IR.Auto.ProxyRelay

/- The gate, administrative and ordinary paths share a single EVM entry point.
   A logical change uses the budget available after paying the gate. -/
namespace FormalEVM.IR.Auto.Batch.PairProxy
open World World.Execution Proof.Account.Proxy ServiceReplay ProxyJournal PairHistory
attribute [local irreducible] World.Execution.run eval World.Execution.drive
set_option maxRecDepth 5500
set_option maxHeartbeats 600000

variable {α β : Type} {left : Model α} {right : Model β} {z : Sum α β}
  {extend : α → β} {d : Config} {j : State} {f : World.Frame} {o : Outcome}
  {entries : List PairScope.Key} {live : LP.Scope} {previous current : List String}

def charged (f : World.Frame) := {f with gas := f.gas - 115}

theorem Selected.routeExists (h : Selected left right d j f live z)
    (l : ReplyBound left.ds d.width) (r : ReplyBound right.ds d.width)
    (supported : RequestsAt left right d j f z) :
    ∃ k, route d j f = some k := by
  unfold route
  split
  · exact ⟨_,rfl⟩
  split
  · exact ⟨_,rfl⟩
  split
  · exact ⟨_,rfl⟩
  obtain ⟨out,ran⟩ := h.existsReceipt supported
  have small : (Calls.data out.exit).length ≤ d.width := by
    cases z with
    | inl a => exact (h.checked.2 out ran).choose_spec.1.replyBound l
    | inr b => exact (h.checked.2 out ran).choose_spec.1.replyBound r
  exact ⟨.delegated out,by rw [ran]; exact ite_eq_left small⟩

def Ready (left : Model α) (right : Model β) (d : Config) (j : State)
    (f : World.Frame) (z : Sum α β) :=
  EVM.read 4 f.data ≠ Proof.Account.Proxy.selector →
  115 ≤ f.gas → RequestsAt left right d j (charged f) z

/-- The receipt comes from the entire gated runtime in the ledger.
    Every result, including a parent failure, has a matching tracked state.
    The post-gate budget is used only in the DSL projection. -/
def Delivers (left : Model α) (right : Model β) (d : Config) (extend : α → β) : Prop :=
  ∀ {j : State} {f : World.Frame} {entries : List PairScope.Key} {z : Sum α β} {keep : Bool},
    Installed d.gatedRuntime j f →
    j.ledger.code d.first = left.code → j.ledger.code d.second = right.code →
    Calls.precompile d.first = false → Calls.precompile d.second = false →
    ¬Gate.locked j f.owner → apart entries = true → Supports left right entries f →
    Tracks left right (PairScope.scope entries) z (project j f.owner) →
    Ready left right d j f z →
    ∃ o u, World.Execution.run j f = some o ∧
      Change left right extend d ⟨j, charged f, o, keep⟩ z u ∧
      Tracks left right (PairScope.scope entries) u (project o.pending f.owner)

theorem delivers (earlier : left.Verified) (later : right.Verified)
    (migration : Migration previous current left.slots right.slots left.pairs right.pairs
      left.safe right.safe extend)
    (choose : Relay left right d d.gatedRuntime)
    (l : ReplyBound left.ds d.width) (r : ReplyBound right.ds d.width) :
    Delivers left right d extend := by
  intro j f entries z keep installed first second one two free apart scope pre support
  have unlocked : j.ledger.state.transient f.owner 0 = 0 := Classical.byContradiction free
  by_cases hit : EVM.read 4 f.data = Proof.Account.Proxy.selector
  · obtain ⟨u,action,post⟩ := adminNext (keep := keep) installed free hit earlier later
      (protects.sound (Bool.and_eq_true_iff.mp apart).1) migration pre
    exact ⟨_,u,gatedAdminRun installed.native installed.image unlocked hit,action,post⟩
  have gate := d.gate
  rw [← installed.image] at gate
  rw [gate.run_open installed.native unlocked]
  split
  next low => exact ⟨_,z,rfl,.failed rfl,pre⟩
  next paid =>
    have chosen : Selected left right d j (charged f) (PairScope.scope entries) z :=
      choose (f := charged f) ⟨installed.direct,installed.image,installed.native⟩
        first second one two free apart scope pre
    obtain ⟨k,routed⟩ := chosen.routeExists l r (support hit (by omega))
    obtain ⟨u,action,post⟩ := chosen.next (extend := extend) (keep := keep) hit routed pre
    exact ⟨_,u,Proof.Account.Proxy.Linked.runs installed.image hit routed,action,post⟩

end FormalEVM.IR.Auto.Batch.PairProxy
