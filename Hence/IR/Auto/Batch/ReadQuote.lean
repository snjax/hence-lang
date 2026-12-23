import Hence.IR.Auto.Batch.ReadForecast
import Hence.IR.Auto.Batch.ExtractGetter

namespace Hence.IR.Auto.Batch.Timed.Calls.ReadForecast
open World.Execution DSL.Fixed FrameProof JournalReplay.Participants
attribute [local irreducible] World.Execution.run

variable {σ : Type} {owner : World.Address} {k : State} {s : σ}
  {ds : List (Endpoint σ)} {bs : List ReadEstimate}
  {i : ServiceReplay.Request} {r : Disposition σ}
  {Q : ServiceReplay.Request → Path σ}

/-- Reuse the same method index for the DSL and the verified gas table.
The envelope check includes the cost of returning a denial. -/
def estimate (reader : ∀ i, Reader (Q i)) (owner : World.Address) (k : State) (s : σ)
    (ds : List (Endpoint σ)) (bs : List ReadEstimate) (i : ServiceReplay.Request) := do
  let tag := Region.sig (World.Pure.input i.frame)
  let index ← ds.findIdx? (fun d : Endpoint σ => tag == FixedEntry.tag d.header)
  let d ← ds[index]?
  let b ← bs[index]?
  NextResolved.check owner k d (fun out => b.frame + out.padding) i
    (request (reader i) k s d b i)

theorem estimated {encode : σ → List Nat} (reader : ∀ i, Reader (Q i))
    (rows : obligations (fun d b => NextFrame encode owner k d b fun j out =>
      Q j out (Remote.program d s (j.credit k) j.frame) b.methods) ds bs)
    (checked : estimate reader owner k s ds bs i = some r) :
    ∃ o, ServiceReplay.driveJournal k [i] = some ([i.record k o],i.settle k o) ∧
      o.exit.success = r.success ∧ PredictedExit encode i.frame.owner (i.credit k) r o := by
  unfold estimate at checked
  obtain ⟨index,_,ans⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨d,method,ans⟩ := Option.bind_eq_some_iff.mp ans
  obtain ⟨b,price,ans⟩ := Option.bind_eq_some_iff.mp ans
  exact NextResolved.replay (forecast := fun j => request (reader j) k s d b j)
    (certified reader (rows.get index method price)) ans

end Hence.IR.Auto.Batch.Timed.Calls.ReadForecast
