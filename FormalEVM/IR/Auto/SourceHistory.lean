import FormalEVM.IR.Auto.HistoryBounds

/-! Project a supported sequence of real executions to logical state changes.
Step itself carries the actual frame and receipt. The projection below is
for state invariants only. It erases failed frames and flags, retaining
the context, arguments and transcript of each successful transition. -/
namespace FormalEVM.IR.Auto.Coverage
open EVM World.Execution DSL.Fixed FrameProof

variable {σ : Type} {ds : List (Endpoint σ)} {encode : σ → List Nat}
    {linked : State → σ → Prop} {j final : State} {a b start : σ}
    {calls : List Invocation} {receipts : List Outcome}

theorem Step.advance {f : World.Frame} {o : Outcome} (step : Step ds encode j a f o b)
    (past : History ds start a) : History ds start b := by
  cases step with
  | abort => exact past
  | @commit d mem _ _ _ tr r path _ _ _ =>
    refine History.step (c := Surface.message j f)
      (xs := Surface.params d.header (World.Pure.input f))
      (locked := false) (static := false) (tr := tr) (ans := .success r) past mem ?_
    unfold Remote.program at path
    cases h : d.header.accepts (Surface.params d.header (World.Pure.input f)) <;>
      simpa only [Endpoint.run,Endpoint.admit,h,Bool.not_true,Bool.not_false,
        Bool.false_or,Bool.false_and,Bool.false_eq_true,↓reduceIte] using path

theorem sourceHistory
    (proof : Explains linked (Step ds encode) calls j a receipts final b) :
    History ds a b := by
  suffices ∀ start, History ds start a → History ds start b from this a .nil
  induction proof with
  | nil => exact fun _ past => past
  | cons _ _ _ step _ ih => exact fun _ past => ih _ (step.advance past)

end FormalEVM.IR.Auto.Coverage
