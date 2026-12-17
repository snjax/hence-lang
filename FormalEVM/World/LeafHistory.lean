import FormalEVM.World.GateFrame

/-! Compose a stateful, callback-free service with an arbitrary call tree.
    The certificate for a service is applied at every actual entry into its
    storage context. The caller may itself reenter, revert, or discard effects. -/
namespace FormalEVM.World.Execution
open Calls

structure LeafSpec (α : Type) where
  target : Address
  accepts : Frame → Prop
  /-- Additional frame-local facts, derived independently of the leaf model. -/
  permit : State → Frame → Prop := fun _ _ => True
  ready : State → α → Prop
  post : State → Frame → Outcome → α → α → Prop
  transport : ∀ {j k s}, ready j s → k.ledger.code target = j.ledger.code target →
    k.ledger.state.current target = j.ledger.state.current target → ready k s
  certify : ∀ {j f a s}, ready j s → f.owner = target → f.codeAt = target → accepts f →
    permit j f → Executed j f a → a.observed = [] ∧ ∃ u, post j f a s u ∧ ready a.pending u

namespace LeafSpec

variable {α : Type} (l : LeafSpec α) {j : State} {p : Process} {a : Outcome} {check : Inspection}

def acceptsAll (xs : List Observation) : Prop :=
  ∀ o ∈ xs, o.frame.owner = l.target → l.accepts o.frame

def inspect : Inspection := fun j f a =>
  f.owner = l.target → f.codeAt = l.target ∧
    ∃ s u, l.ready j s ∧ l.post j f a s u ∧ l.ready a.pending u

/-- Track the model saved at frame entry, its current value and the value
    on exit. A failed intermediate frame restores its own checkpoint even
    if several successful descendants have already updated the model. -/
inductive Flow : State → Process → Outcome → α → α → α → Prop
  | next {j p q a s u v} (move : step p = .next q)
      (rest : Flow j q a s u v) : Flow j p a s u v
  | halt {j p e left s u} (stop : step p = .halt e left) :
      Flow j p (close j p e left) s u (if e.success then u else s)
  | enter {j p t a b s u v w} (move : step p = .enter t)
      (ran : Executed t.entry t.child b)
      (direct : t.child.owner = l.target →
        t.child.codeAt = l.target ∧ l.ready t.entry u ∧ l.post t.entry t.child b u v ∧
          l.ready b.pending v ∧ b.observed = [])
      (nested : t.child.owner ≠ l.target → Flow t.entry (start t.entry t.child) b u u v)
      (rest : Flow j (resume t b) a s (if b.exit.success then v else u) w) :
      Flow j p a s u w

/-- Reverting an enclosing frame restores both checkpoints, even when
    some of its descendants committed successfully. -/
theorem Flow.rollback {l : LeafSpec α} {s u v} (flow : l.Flow j p a s u v)
    (failed : a.exit.success = false) : a.pending = j ∧ v = s := by
  induction flow with
  | halt => simp only [close] at failed ⊢; simp [failed]
  | next _ _ ih => exact ih failed
  | enter _ _ _ _ _ _ ih => exact ih failed

/-- Only the leaf's installed image and persistent slots are carried. Every
    other component is taken from the actual frame when certifying it. -/
theorem watch {s u : α} (tree : Watched check j p a) (saved : l.ready j s)
    (now : l.ready p.journal u) (away : p.env.owner ≠ l.target)
    (scope : l.acceptsAll a.observed)
    (access : ∀ ⦃k f o⦄, check k f o → f.owner = l.target → l.permit k f) :
    Watched l.inspect j p a ∧ ∃ v, l.Flow j p a s u v ∧ l.ready a.pending v := by
  induction tree generalizing s u with
  | next move _ ih =>
    have next := Gate.localStep move
    have same := next.foreign _ (Ne.symm away)
    obtain ⟨rest,v,flow,last⟩ := ih saved (l.transport now same.code same.persistent)
      (next.owner.symm ▸ away) scope
    exact ⟨.next move rest,v,.next move flow,last⟩
  | halt stop =>
    refine ⟨.halt stop,_,.halt stop,?_⟩
    simp only [close]
    split <;> assumption
  | @enter j p t a b move ran seen child rest ih ih' =>
    have call := entered (Gate.localEnter move).1
    have same := Gate.entry_frozen call (Gate.Intact.refl l.target p.journal.ledger).toFrozen
    have entry : l.ready t.entry u := l.transport now same.code same.persistent
    have covers : l.acceptsAll (⟨t.msg.kind,t.child,b.exit,b.gasLeft⟩ :: b.observed) := by
      obtain ⟨visits,h,_⟩ := rest.observations
      intro o mem
      apply scope o
      rw [h]
      exact List.mem_append_left _ (List.mem_append_right _ mem)
    have visit : ∃ v, Watched l.inspect t.entry (start t.entry t.child) b ∧ l.ready b.pending v ∧
        (t.child.owner = l.target → l.post t.entry t.child b u v ∧ b.observed = []) ∧
        (t.child.owner ≠ l.target → l.Flow t.entry (start t.entry t.child) b u u v) := by
      by_cases here : t.child.owner = l.target
      · obtain ⟨empty,v,post,after⟩ := l.certify entry here (Gate.route call.dispatch away here)
          (covers _ (.head _) here) (access seen here) ran
        exact ⟨v,Gate.noCalls child empty,after,fun _ => ⟨post,empty⟩,fun ne => (ne here).elim⟩
      obtain ⟨nested,v,flow,last⟩ := ih entry entry here (fun o mem => covers o (.tail _ mem))
      exact ⟨v,nested,last,fun eq => (here eq).elim,fun _ => flow⟩
    obtain ⟨v,nested,last,direct,other⟩ := visit
    have paused : l.ready t.suspended.journal u := by
      rw [call.touch]
      exact l.transport now rfl rfl
    have settled : l.ready (b.finish t.suspended.journal) (if b.exit.success then v else u) := by
      unfold Attempt.finish
      split <;> assumption
    have outside : (resume t b).env.owner ≠ l.target := by
      change t.suspended.env.owner ≠ l.target
      rw [call.owner]; exact away
    obtain ⟨tail,w,flow,final⟩ := ih' saved (l.transport settled rfl rfl) outside scope
    have code := Gate.route call.dispatch away
    exact ⟨.enter move ran (fun h => ⟨code h,u,v,entry,(direct h).1,last⟩) nested tail,
      w,.enter move ran (fun h => ⟨code h,entry,(direct h).1,last,(direct h).2⟩) other flow,final⟩

end LeafSpec
end FormalEVM.World.Execution
