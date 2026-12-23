import Hence.IR.Auto.Batch.MoveForecast
import Hence.IR.Auto.Batch.JournalEnvelope

/-! Resolve a raw journal request against two checked row families.
The method, schedule, disposition and sufficient frame gas are all computed. -/
namespace Hence.IR.Auto.Batch.Timed.Calls.MoveForecast
open World.Execution DSL.Fixed FrameProof JournalReplay.Participants
set_option maxHeartbeats 800000
attribute [local irreducible] World.Execution.run

variable {Scope σ : Type} {peer : ReadPeer Scope} {mix : Mixed peer}
  {oracle : Oracle peer} {owner : World.Address} {k : State} {a : σ}
  {single both : List (Endpoint σ)} {xs ys bs : List MoveEstimate}
  {i : ServiceReplay.Request} {r : Disposition σ}

/-- Retain a mode bit from the checked row group. Never infer the role
of a method from one observed path through its conditional calls. -/
def selection (single both : List (Endpoint σ)) (bs : List MoveEstimate)
    (i : ServiceReplay.Request) : Option ((Bool × Endpoint σ) × MoveEstimate) :=
  let tag := Region.sig (World.Pure.input i.frame)
  let ds := single.map (false,·) ++ both.map (true,·)
  (ds.zip bs).find? fun ((_,d),_) => tag == FixedEntry.tag d.header

def estimate (dom : Domain mix) (s : Snapshot mix oracle) (owner : World.Address)
    (k : State) (a : σ) (single both : List (Endpoint σ)) (bs : List MoveEstimate)
    (i : ServiceReplay.Request) : Option (Disposition σ) := do
  let ((multi,d),b) ← selection single both bs i
  NextResolved.check owner k d (fun _ => b.frame) i
    ((request dom multi s k a d i).map Prediction.out)

private theorem group {multi : Bool} {P : Bool → Endpoint σ → MoveEstimate → Prop}
    (ok : obligations (P multi) single xs) :
    single.length = xs.length ∧
    ∀ x ∈ (single.map (multi,·)).zip xs, P x.1.1 x.1.2 x.2 := by
  induction single generalizing xs with
  | nil => cases xs <;> simp [obligations] at *
  | cons d ds ih =>
    cases xs with
    | nil => contradiction
    | cons b bs =>
      obtain ⟨same,more⟩ := ih ok.2
      exact ⟨congrArg Nat.succ same, by
        intro x h
        rcases List.mem_cons.mp h with rfl | h
        · exact ok.1
        · exact more _ h⟩

theorem estimated {encode : σ → List Nat} (dom : Domain mix) (s : Snapshot mix oracle)
    (split : bs = xs ++ ys)
    (coins : obligations (Moves.Next encode false mix owner s.book s.ledger k a) single xs)
    (mixed : obligations (Moves.Next encode true mix owner s.book s.ledger k a) both ys)
    (checked : estimate dom s owner k a single both bs i = some r) :
    ∃ o, ServiceReplay.driveJournal k [i] = some ([i.record k o],i.settle k o) ∧
      o.exit.success = r.success ∧ PredictedExit encode i.frame.owner (i.credit k) r o := by
  let P := fun m => Moves.Next encode m mix owner s.book s.ledger k a
  obtain ⟨len,left⟩ := group (P:=P) coins
  have right := (group (P:=P) mixed).2
  unfold estimate at checked
  obtain ⟨⟨⟨multi,d⟩,b⟩,hit,ans⟩ := Option.bind_eq_some_iff.mp checked
  dsimp only [selection] at hit
  rw [split,List.zip_append (by simpa using len)] at hit
  have row : P multi d b := by
    rcases List.mem_append.mp (List.mem_of_find?_eq_some hit) with h|h
    · exact left _ h
    · exact right _ h
  exact NextResolved.replay (forecast:=fun j => (request dom multi s k a d j).map Prediction.out)
    (certified dom s row) ans

end Hence.IR.Auto.Batch.Timed.Calls.MoveForecast
