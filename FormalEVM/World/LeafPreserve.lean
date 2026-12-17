import FormalEVM.World.LeafHistory
import FormalEVM.World.Metered

namespace FormalEVM.World.Execution.LeafSpec

variable {α : Type} {l : LeafSpec α} {j p a s u v}

/-- The flattened receipt keeps earlier calls even on the rollback path. -/
theorem Flow.observations (flow : l.Flow j p a s u v) : p.observations ⊆ a.observed := by
  induction flow with
  | next move _ ih => rw [← historyNext move]; exact ih
  | halt => exact List.Subset.refl _
  | enter move _ _ _ _ _ rest =>
    rw [← historyEnter move]
    exact fun _ h => rest (List.mem_append_left _ h)

/-- An invariant checked at reached leaf frames survives arbitrary nesting.
    Failed children and ancestors restore their respective checkpoints. -/
theorem Flow.preserve (flow : l.Flow j p a s u v) (P : α → Prop) (saved : P s) (now : P u)
    (step : ∀ x ∈ a.observed, x.frame.owner = l.target →
      ∀ k o b d, l.post k x.frame o b d → P b → P d) : P v := by
  induction flow with
  | next _ _ ih => exact ih saved now step
  | halt => split <;> assumption
  | @enter _ _ t a b _ _ _ _ _ _ direct _ tail child rest =>
    have seen : (⟨t.msg.kind,t.child,b.exit,b.gasLeft⟩ :: b.observed) ⊆ a.observed :=
      fun _ mem => tail.observations (List.mem_append_right _ mem)
    refine rest saved ?_ step
    split
    · by_cases own : t.child.owner = l.target
      · exact step _ (seen (.head _)) own _ _ _ _ (direct own).2.2.1 now
      · exact child own now now (fun x mem => step x (seen (.tail _ mem)))
    · exact now

end FormalEVM.World.Execution.LeafSpec
