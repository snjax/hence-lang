import FormalEVM.World.GateFrame

/-! Compose a stateful, callback-free service with an arbitrary call tree.
    The certificate for a service is applied at every actual entry into its
    storage context. The caller may itself reenter, revert, or discard effects. -/
namespace FormalEVM.World.Execution
open Calls

structure LeafSpec where
  target : Address
  accepts : Frame → Prop
  ready : State → Prop
  post : Inspection
  transport : ∀ {j k}, ready j → k.ledger.code target = j.ledger.code target →
    k.ledger.state.current target = j.ledger.state.current target → ready k
  certify : ∀ {j f a}, ready j → f.owner = target → f.codeAt = target → accepts f →
    Executed j f a → a.observed = [] ∧ post j f a ∧ ready a.pending

namespace LeafSpec

variable (l : LeafSpec) {j : State} {p : Process} {a : Outcome} {check : Inspection}

def acceptsAll (xs : List Observation) : Prop :=
  ∀ o ∈ xs, o.frame.owner = l.target → l.accepts o.frame

def inspect : Inspection := fun j f a =>
  f.owner = l.target → f.codeAt = l.target ∧ l.ready j ∧ l.post j f a ∧ l.ready a.pending

/-- Only the leaf's installed image and persistent slots are carried. Every
    other component (notably static mode, caller and gas) is taken from the
    actual frame when applying its semantic certificate. -/
theorem watch (tree : Watched check j p a) (saved : l.ready j)
    (now : l.ready p.journal) (away : p.env.owner ≠ l.target)
    (scope : l.acceptsAll a.observed) :
    Watched l.inspect j p a ∧ l.ready a.pending := by
  induction tree with
  | next move _ ih =>
    have next := Gate.localStep move
    have same := next.foreign _ (Ne.symm away)
    obtain ⟨rest,last⟩ := ih saved (l.transport now same.code same.persistent)
      (next.owner.symm ▸ away) scope
    exact ⟨.next move rest,last⟩
  | halt stop =>
    refine ⟨.halt stop,?_⟩
    simp only [close]
    split <;> assumption
  | @enter j p t a b move ran _ child rest ih ih' =>
    have call := entered (Gate.localEnter move).1
    have same := Gate.entry_frozen call (Gate.Intact.refl l.target p.journal.ledger).toFrozen
    have entry : l.ready t.entry := l.transport now same.code same.persistent
    have covers : l.acceptsAll (⟨t.msg.kind,t.child,b.exit,b.gasLeft⟩ :: b.observed) := by
      obtain ⟨visits,h,_⟩ := rest.observations
      intro o mem
      apply scope o
      rw [h]
      exact List.mem_append_left _ (List.mem_append_right _ mem)
    have visit : l.inspect t.entry t.child b ∧
        Watched l.inspect t.entry (start t.entry t.child) b ∧ l.ready b.pending := by
      by_cases here : t.child.owner = l.target
      · have code := Gate.route call.dispatch away here
        obtain ⟨empty,post,after⟩ := l.certify entry here code (covers _ (.head _) here) ran
        exact ⟨fun _ => ⟨code,entry,post,after⟩,Gate.noCalls child empty,after⟩
      exact ⟨fun eq => (here eq).elim,ih entry entry here (fun o mem => covers o (.tail _ mem))⟩
    have paused : l.ready t.suspended.journal := by
      rw [call.touch]
      exact l.transport now rfl rfl
    have settled : l.ready (b.finish t.suspended.journal) := by
      unfold Attempt.finish
      split
      · exact visit.2.2
      · exact paused
    have resumed : l.ready (resume t b).journal := l.transport settled rfl rfl
    have outside : (resume t b).env.owner ≠ l.target := by
      change t.suspended.env.owner ≠ l.target
      rw [call.owner]; exact away
    obtain ⟨tail,last⟩ := ih' saved resumed outside scope
    exact ⟨.enter move ran visit.1 visit.2.1 tail,last⟩

end LeafSpec
end FormalEVM.World.Execution
