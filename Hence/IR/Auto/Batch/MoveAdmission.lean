import Hence.IR.Auto.Batch.MoveBudgets
import Hence.IR.Auto.Batch.ReadTotal
import Hence.IR.Auto.Batch.MoveTotal
import Hence.DSL.Fixed.StrictCalls

/-! Generate a move forecast from the selected DSL endpoint and peer coverage.
The zero-bound envelope permits any frame budget. `replay` separately classifies
the physical receipt, including parent and child gas shortfalls. -/
namespace Hence.IR.Auto.Batch.Timed.Calls.MoveForecast
open World.Execution DSL.Fixed FrameProof JournalReplay.Participants
variable {σ : Type} {P ok : Request → Prop}

/-- A local reason is a valid forecast. A child revert must propagate immediately. -/
theorem checked_covered {prog : Flow (Result σ)} (safe : prog.StrictCalls P)
    (supports : ∀ q, P q → q.method.accepts q.args = true → ok q) :
    Covered ok (checked prog) := by
  induction prog with
  | fail | reason => trivial
  | done => rfl
  | call q k ih =>
    obtain ⟨allow,valid,halt,next⟩ := safe
    rw [checked,ite_eq_left (show ReadForecast.stops (k .reverted) = true by rw [halt]; rfl)]
    exact ⟨supports q allow valid, fun n h => ih _ (next n h)⟩

variable {Scope : Type} {peer : ReadPeer Scope} {mix : Mixed peer} {oracle : Oracle peer}
  {owner : World.Address} {k : State} {s : σ} {d : Endpoint σ} {ds : List (Endpoint σ)}
  {ids : List Nat} {i : ServiceReplay.Request} {encode : σ → List Nat}
  {events : List Event} {rt : EVM.Bytes} {router : Bucket.Plan} {groups : List (Coverage.Group σ)}

/-- Select and forecast an admitted writable row using only pre-call inputs. -/
theorem allGas_total {policy : σ → Context → Request → Prop}
    (dom : Domain mix) (snap : Snapshot mix oracle)
    (complete : Coverage.Complete rt router encode events ds groups)
    (mem : d ∈ pick ds ids) (admitted : NextResolved.envelope owner k d i 0)
    (writable : d.header.view = false) (safe : Endpoint.StrictCalls policy d)
    (supports : ∀ q, policy s (Surface.message (i.credit k) i.frame) q →
      q.method.accepts q.args = true → Available dom true i.frame.owner oracle q) :
    ∃ r, allGas dom snap owner k s ds ids i = some r := by
  obtain ⟨idx,found,row⟩ := ReadForecast.selected complete mem admitted.2.2.2.2.1
  have flow : (Remote.program d s (i.credit k) i.frame).StrictCalls
      (policy s (Surface.message (i.credit k) i.frame)) :=
    safe s (Surface.message _ _) i.frame.sender.isLt i.frame.owner.isLt _
  obtain ⟨p,ran,decoded⟩ := predict_total dom true i.frame.owner snap (checked_covered flow supports)
  obtain ⟨r,hit⟩ := Option.isSome_iff_exists.mp decoded
  refine ⟨r,?_⟩
  unfold allGas
  refine Option.bind_eq_some_iff.mpr ⟨idx,found,Option.bind_eq_some_iff.mpr ⟨d,row,?_⟩⟩
  simp only [writable,Bool.false_eq_true,↓reduceIte]
  exact Option.filter_eq_some_iff.mpr ⟨Option.bind_eq_some_iff.mpr ⟨p,ran,hit⟩,decide_eq_true admitted⟩

end Hence.IR.Auto.Batch.Timed.Calls.MoveForecast
