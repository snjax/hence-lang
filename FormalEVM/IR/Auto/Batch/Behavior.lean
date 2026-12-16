import FormalEVM.DSL.Fixed.Trace
import FormalEVM.DSL.Fixed.Normalize

/-! The same request must have the same DSL answer for the same transcript,
    including static and locked invocations and rejected transcripts.
    Project the new state to the old slot prefix. Gas is outside this relation. -/
namespace FormalEVM.IR.Auto.Batch.Timed
open DSL.Fixed

variable {α β γ : Type} {project : β → α}

def projectAnswer (forget : β → α) : Answer (Result β) → Answer (Result α)
  | .success r => .success ⟨forget r.state,r.values,r.logs⟩
  | .revert why => .revert why
  | .staticViolation => .staticViolation

def MatchesBody (forget : β → α) (old : Flow (Result α)) (new : Flow (Result β)) :=
  ∀ tr, (new.replay tr).map (projectAnswer forget) = old.replay tr

/-- Match a shared computation once, for all possible returned values.
    Calls must agree even on their requested address, arguments and order. -/
theorem MatchesBody.bind {head : Flow γ} {f : γ → Flow (Result α)} {g : γ → Flow (Result β)}
    (rest : ∀ x, MatchesBody project (f x) (g x)) :
    MatchesBody project (head >>= f) (head >>= g) := by
  induction head with
  | done x => exact rest x
  | call req k ih =>
    rintro (_ | ⟨⟨act,r⟩,tr⟩)
    · rfl
    · simp only [Bind.bind,Flow.bind,Flow.replay]
      split
      · exact ih r tr
      · rfl
  | _ => intro tr; cases tr <;> rfl

theorem MatchesBody.done {r : Result β} :
    MatchesBody project (pure ⟨project r.state,r.values,r.logs⟩) (pure r) := by
  intro tr
  cases tr <;> rfl

/-- A result adapter (e.g. a boolean acknowledgement) can wrap an entire
checked update. Expose the shared computation without evaluating it. -/
theorem MatchesBody.nested {δ ε : Type} {head : Flow γ} {f : γ → Flow δ} {g : γ → Flow ε}
    {left : δ → Flow (Result α)} {right : ε → Flow (Result β)}
    (rest : ∀ x, MatchesBody project (f x >>= left) (g x >>= right)) :
    MatchesBody project ((head >>= f) >>= left) ((head >>= g) >>= right) := by
  simp only [Bind.bind, Normalize.bindAssoc]
  exact MatchesBody.bind rest

def HasMatch (forget : β → α) (old : Endpoint α) (new : List (Endpoint β)) :=
  ∃ replacement ∈ new, old.header = replacement.header ∧
    ∀ s c xs locked static tr,
      (replacement.run s c xs locked static tr).map (projectAnswer forget) =
        old.run (forget s) c xs locked static tr

def KeepsBehavior (forget : β → α) (old : List (Endpoint α)) (new : List (Endpoint β)) :=
  ∀ d ∈ old, HasMatch forget d new

variable {d : Endpoint α} {e : Endpoint β} {ds : List (Endpoint α)} {es : List (Endpoint β)}

theorem HasMatch.here (same : d.header = e.header)
    (proof : ∀ s c xs, MatchesBody project (d.body (project s) c xs) (e.body s c xs)) :
    HasMatch project d (e :: es) := by
  refine ⟨e, .head _, same, ?_⟩
  intro s c xs locked static tr
  unfold Endpoint.run
  rw [same]
  split
  · cases tr <;> rfl
  split
  · split <;> rfl
  exact proof s c xs tr

theorem HasMatch.later (hit : HasMatch project d es) :
    HasMatch project d (e :: es) := by
  obtain ⟨m,mem,h⟩ := hit
  exact ⟨m,.tail _ mem,h⟩

theorem KeepsBehavior.cons (hit : HasMatch project d es)
    (tail : KeepsBehavior project ds es) : KeepsBehavior project (d :: ds) es := by
  intro m hm
  rcases List.mem_cons.mp hm with rfl|mem
  · exact hit
  · exact tail _ mem

theorem KeepsBehavior.nil : KeepsBehavior project [] es := by
  intro d mem
  cases mem

/-- Match by header across arbitrary reordering and additions. Only equal
    computations can advance across a bind. In particular a changed guard,
    output word, event or update cannot be silently discarded. -/
macro "verify_fixed_behavior" : tactic =>
  `(tactic| (
    repeat' first
      | exact KeepsBehavior.nil
      | refine KeepsBehavior.cons ?_ ?_
      | refine HasMatch.here rfl ?_
      | refine HasMatch.later ?_
      | intro s c xs
      | exact MatchesBody.done
      | refine MatchesBody.bind ?_; intro x
      | refine MatchesBody.nested ?_; intro x
    all_goals fail "could not preserve the behavior of a published method"))

end FormalEVM.IR.Auto.Batch.Timed
