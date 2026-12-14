import FormalEVM.Stable.History

namespace FormalEVM.Stable
open World World.Execution DSL.Examples.Stable
set_option maxRecDepth 16000

variable {k : Scopes} {j final : State} {z t last : System}
  {f : Frame} {out : Outcome} {calls : List Invocation} {receipts : List Outcome}

/-- Project state changes into the independent mathematical history. Calls that
    do not change pool state, including direct token transfers, can be erased. -/
theorem Step.project {s : DSL.State} (step : Step k j z f out t)
    (prior : History s z.pool) : History s t.pool := by
  cases step with
  | rejected => exact prior
  | token => exact prior
  | decoded _ _ _ _ change =>
    cases change with
    | unchanged => exact prior
    | seed proof =>
      have ok := (proof.spec _ _).mpr ⟨rfl,rfl⟩
      exact prior.call ((DSL.Contract.enter_free ..).mpr ok)
    | trade _ proof =>
      have ok := (proof.spec _ _).mpr ⟨rfl,rfl⟩
      exact prior.call ((DSL.Contract.enter_free ..).mpr ok)

theorem projectHistory (trace : Explains (Linked k) (Step k) calls j z receipts final last) :
    History z.pool last.pool := by
  suffices ∀ s, History s z.pool → History s last.pool from this _ (.start _)
  induction trace with
  | nil => exact fun _ prior => prior
  | cons _ _ _ next _ ih => exact fun s prior => ih s (next.project prior)

/-- The invariant level and issued LP rights survive every finite series
    of supported frames, including donations, invalid requests and failures. -/
theorem noDilution (h : Linked k j z) (ok : ∀ i ∈ calls, Supported k i.frame) :
    ∃ receipts final last, series calls j = some (receipts,final) ∧
      Linked k final last ∧ Progress z.pool last.pool := by
  obtain ⟨rs,endState,t,run,trace,linked⟩ := history h ok
  exact ⟨rs,endState,t,run,linked,((projectHistory trace).progress h.valid.valid).2⟩

end FormalEVM.Stable
