import FormalEVM.IR.Auto.Remote.Sequence.Core
import FormalEVM.World.LogHistory

/-! Successful execution identifies an ordered path from the initial
    journal to the one against which local events are appended. Every
    mutable child contributes its actual journal, including its descendants. -/
namespace FormalEVM.IR.Auto.FrameProof.Remote.Sequence
open EVM World World.Execution DSL.Fixed

variable {σ : Type}

/-- A successful branch through the DSL replies, justified by actual
    external executions or the protocol's EVM depth refusal. -/
inductive Completed (f : World.Frame) (last : State) (res : Result σ) :
    State → List Observation → DSL.Fixed.Flow (Result σ) → Prop where
  | here {obs} : Completed f last res last obs (.done res)
  | deep {j obs req resume p target kind}
      (site : Sent j f obs req p target kind) (full : j.depth+1 > 1024)
      (sub : Completed f last res j obs (resume .reverted)) :
      Completed f last res j obs (.call req resume)
  | answered {j obs req resume p target kind a}
      (site : Sent j f obs req p target kind) (fits : j.depth+1 ≤ 1024)
      (actual : run (kind.entry p target) (kind.child p target req) = some a)
      (sub : Completed f last res (kind.after j f a)
        (obs ++ kind.visits p target req a) (resume (kind.reply a.exit))) :
      Completed f last res j obs (.call req resume)

variable {j last : State} {f : World.Frame} {res : Result σ}
    {obs : List Observation} {prog : DSL.Fixed.Flow (Result σ)}

theorem Sent.journal {req p target kind} (site : Sent j f obs req p target kind) :
    (kind.entry p target).ledger.state.logs = j.ledger.state.logs := by
  obtain ⟨_,_,_,t,h,logs⟩ := site.before
  suffices eq : p.journal.ledger.state.logs = j.ledger.state.logs by cases kind <;> exact eq
  rw [h.ledger]
  exact logs

theorem Completed.preserves (ok : Completed f last res j obs prog) :
    j.ledger.state.logs <+: last.ledger.state.logs := by
  induction ok with
  | here => exact List.prefix_refl _
  | deep _ _ _ ih => exact ih
  | @answered j obs req resume p target kind a site fits actual sub ih =>
    cases kind with
    | read => exact ih
    | move mode =>
      have prior := logs_prefix actual
      rw [site.journal] at prior
      exact List.IsPrefix.trans prior ih

end FormalEVM.IR.Auto.FrameProof.Remote.Sequence
