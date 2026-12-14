import FormalEVM.Token.External

namespace FormalEVM.Token.External
open World World.Execution
open DSL.Examples.Token (Reachable)

variable {keys : Scope} {s : DSL.State} {j : State} {f : Frame} {a : Outcome} {m : Method}

/-- On a successful boolean method the parent receives a canonical ABI true,
    the exact DSL effects and a valid representation of the post-state. -/
structure Success (keys : Scope) (s : DSL.State) (j : State) (f : Frame)
    (m : Method) (a : Outcome) : Prop where
  data : a.exit = .returned (EVM.write 32 1)
  transition : ∃ effects t,
    (∀ out next, Admits m (Pure.input f) (context j f) s out next ↔
      out = ⟨.success 1,effects⟩ ∧ next = t) ∧
    Reachable t ∧ Represents keys (project a.pending f.owner) t ∧
    Trace (context j f) (project j f.owner) effects a.pending.ledger.state.logs

theorem Summary.success (info : Summary keys s j f a)
    (decode : Decodes m (Pure.input f)) (output : (method m).output = .bool)
    (success : a.exit.success = true) : Success keys s j f m a := by
  obtain ⟨t,why,valid,post⟩ := info.history
  have obs := info.physical
  unfold localRun at obs
  cases why with
  | @view tag value ok read _ _ =>
    have eq := unambiguous ok decode
    subst tag
    contradiction
  | plain explanation =>
    cases explanation with
    | rejected bad => exact False.elim (bad _ decode)
    | @decoded methodTag out next accepted only spec receipt =>
      have same : methodTag = m := only m decode
      subst methodTag
      rw [output] at receipt
      dsimp only [message] at receipt
      cases receipt with
      | readonly _ run =>
        rw [run] at obs
        cases obs; contradiction
      | revert _ _ run =>
        rw [run] at obs
        split at obs <;> cases obs <;> contradiction
      | @commit value effects next data physical cost need wire logs rep _ _ run =>
        cases wire
        rw [run] at obs
        split at obs
        · cases obs; contradiction
        next enough =>
          cases obs
          change Reachable (advance s next
            (EVM.Storage.run (j.ledger.code f.codeAt) (Pure.input f) (context j f) f.gas (project j f.owner)).1) at valid
          rw [run,ite_eq_right enough] at valid
          refine ⟨rfl,effects,next,spec,valid,?_,logs⟩
          change Represents keys (project (patch j f.owner physical) f.owner) next
          rw [project_patch]
          exact rep

theorem Summary.boolean (info : Summary keys s j f a)
    (_installed : j.ledger.code f.codeAt = code)
    (decode : Decodes m (Pure.input f)) (output : (method m).output = .bool)
    (success : a.exit.success = true) : Success keys s j f m a :=
  info.success decode output success

end FormalEVM.Token.External
