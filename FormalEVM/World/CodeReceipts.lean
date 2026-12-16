import FormalEVM.World.CodeNetwork

/-! Project a verified external contract's execution specification onto
    its actual calls. This requires a specification that proves a receipt,
    including for failure. A success-only implication cannot supply one. -/
namespace FormalEVM.World.Execution.Coverage

variable {j k : State} {f g : Frame} {root p : Process} {t : Call} {a : Outcome}

theorem Reached.eval_eq (path : Reached root p) (j : State) : eval j root = eval j p := by
  induction path with
  | start => rfl
  | next _ move ih => rw [ih, eval_next move]
  | returned _ move ran ih => rw [ih, eval_enter (entered_step move), ran]; rfl

/-- The child receipt is the one consumed by the continuation that produces
    the certified enclosing outcome, even when the enclosing frame reverts. -/
theorem Reached.receipt (path : Reached (Execution.start j f) p) (move : step p = .enter t)
    (ran : run j f = some a) :
    ∃ b, run t.entry t.child = some b ∧ eval j (resume t b) = some a := by
  have done : eval j (Execution.start j f) = some a := by
    unfold run at ran
    split at ran
    · contradiction
    · exact ran
  rw [path.eval_eq, eval_enter (entered_step move)] at done
  cases h : run t.entry t.child <;> rw [h] at done
  · contradiction
  · exact ⟨_, rfl, done⟩

theorem Descendant.receipt (node : Descendant j f k g) (ran : run j f = some a) :
    ∃ b, run k g = some b := by
  induction node with
  | root => exact ⟨a, ran⟩
  | enter _ path move ih =>
    obtain ⟨_, parent⟩ := ih
    obtain ⟨b, child, _⟩ := path.receipt move parent
    exact ⟨b, child⟩

/-- A caller may retain the external postcondition and reuse execution
    coverage for every nested callback. No claim of opcode coverage for
    unreachable bytes or of success for the children follows. -/
structure Receipts (j : State) (f : Frame) (post : Outcome → Prop) : Prop where
  verified : ∃ a, run j f = some a ∧ post a

namespace Receipts
variable {post : Outcome → Prop}

theorem of_spec (cert : ∃ a, run j f = some a ∧ post a) : Receipts j f post :=
  ⟨cert⟩

theorem of_transition {α : Type} {spec : Outcome → α → Prop}
    (cert : ∃ a s, run j f = some a ∧ spec a s) : Receipts j f (fun a => ∃ s, spec a s) := by
  obtain ⟨a, s, ran, transition⟩ := cert
  exact of_spec ⟨a, ran, s, transition⟩

theorem nested (h : Receipts j f post) (node : Descendant j f k g) :
    ∃ b, run k g = some b :=
  h.verified.elim fun _ result => node.receipt result.1

theorem called (h : Receipts j f post) (path : Reached (start j f) p)
    (move : step p = .enter t) :
    ∃ b a, run t.entry t.child = some b ∧ eval j (resume t b) = some a ∧
      run j f = some a ∧ post a := by
  obtain ⟨a, ran, ok⟩ := h.verified
  obtain ⟨b, child, continuation⟩ := path.receipt move ran
  exact ⟨b, a, child, continuation, ran, ok⟩

theorem children (h : Receipts j f post) : Children j f :=
  fun _ _ reached move => h.nested (.enter .root reached move)

end Receipts
end FormalEVM.World.Execution.Coverage
