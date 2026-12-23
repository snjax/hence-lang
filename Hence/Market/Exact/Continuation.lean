import Hence.Market.Exact.Progress
import Hence.World.CodeObservations
import Hence.IR.Auto.ServiceEffects

/-! Compose early-exit summaries through local children. A successful
    collection may change the token ledger. Subsequent calls can rely on
    the storage of every other contract, the code map and ETH balances. -/
namespace Hence.World.Execution.Coverage
open Calls

/-- The opcode scan rules out entered children even under a dynamic jump.
    A local step can modify storage only in its own context. -/
theorem local_frames {j : State} {f : Frame} {a : Outcome} {code : Bytes}
    (ok : localOnly code = true) (img : j.ledger.code f.codeAt = code)
    (ran : run j f = some a) :
    a.pending.ledger.balance = j.ledger.balance ∧
    ∀ x, x ≠ f.owner → Gate.Intact x j.ledger a.pending.ledger := by
  have tree := (watchRun (protect := fun _ _ _ => True) (fun _ _ => trivial) rfl ran).2.1
  suffices keep : ∀ {p : Process} {b : Outcome}, Reached (start j f) p →
      Watched (fun _ _ _ => True) j p b →
      p.env.owner = f.owner → p.journal.ledger.balance = j.ledger.balance →
      (∀ x, x ≠ f.owner → Gate.Intact x j.ledger p.journal.ledger) →
      b.pending.ledger.balance = j.ledger.balance ∧
      ∀ x, x ≠ f.owner → Gate.Intact x j.ledger b.pending.ledger from
    keep .start tree rfl rfl (fun _ _ => .refl _ _)
  intro p b atPC path
  clear tree ran
  induction path with
  | next move _ ih =>
    intro owner funds prev
    have loc := Gate.localStep move
    exact ih img (.next atPC move) (loc.owner.trans owner)
      ((IR.Auto.ServiceReplay.localEffects move).balance.trans funds)
      (fun x ne => (prev x ne).trans (loc.foreign x (by rw [owner]; exact ne)))
  | halt =>
    intro _ funds prev
    simp only [close]
    split
    · exact ⟨funds,prev⟩
    · exact ⟨rfl,fun _ _ => .refl _ _⟩
  | enter move => exact (noChild ok img atPC move).elim

end Hence.World.Execution.Coverage

namespace Hence.Market.Exact.Closed
open World World.Execution World.Calls
set_option maxRecDepth 32000
set_option maxHeartbeats 450000
attribute [local irreducible] run
variable {j : State} {p : Process} {asset : Address} {ret : Nat} {tail : List Nat}
    {k : Process → Option Outcome}

/-- Preserve the footprint required by a later call in a sequence.
    An early revert, refusal or exception still has a definite result. -/
theorem transferKeeping {req : Transfer.Request} (ok : leaf p.journal.ledger.code asset = true)
    (done : ∀ q, q.env.owner = p.env.owner → q.journal.ledger.code = p.journal.ledger.code →
      q.journal.ledger.balance = p.journal.ledger.balance →
      (∀ x, x ≠ asset → Gate.Intact x p.journal.ledger q.journal.ledger) →
      Closed j (k q)) : Closed j (token j p asset req ret tail k) := by
  let q := Token.ready p asset req ret tail
  have same : (Transfer.entry q asset).ledger = p.journal.ledger := by
    have h := congrArg Journal.ledger (patch_project p.journal p.env.owner)
    exact h
  obtain ⟨nat,loc⟩ := Bool.and_eq_true_iff.mp ok
  have img : (Transfer.entry q asset).ledger.code (Transfer.child q asset req).codeAt =
      p.journal.ledger.code asset := by rw [same]; rfl
  obtain ⟨a,ran⟩ := Coverage.local_total loc img (by simpa [Transfer.child] using nat)
  have ⟨funds,keep⟩ := Coverage.local_frames loc img ran
  have post := (watchRun (protect := fun _ _ _ => True) (fun _ _ => trivial) rfl ran).2.2
  rw [same] at post funds keep
  unfold token
  dsimp only
  split
  · exact exception
  split
  · exact exception
  split
  · exact rejected
  rw [ran,Option.bind_some]
  split
  · apply low
    refine done _ rfl ?_ ?_ ?_
    · change (a.finish (q.journal.touch asset)).ledger.code = _
      unfold Attempt.finish
      split
      · exact post
      · exact congrArg Ledger.code same
    · change (a.finish (q.journal.touch asset)).ledger.balance = _
      unfold Attempt.finish
      split
      · exact funds
      · exact congrArg Ledger.balance same
    · intro x away
      change Gate.Intact x p.journal.ledger (a.finish (q.journal.touch asset)).ledger
      unfold Attempt.finish
      split
      · exact keep x away
      · rw [show (q.journal.touch asset).ledger = p.journal.ledger from same]
        exact Gate.Intact.refl _ _
  · exact rejected

theorem queryKeeping {x : Nat} (ok : leaf p.journal.ledger.code asset = true)
    (done : ∀ q, q.env.owner = p.env.owner → q.journal.ledger = p.journal.ledger →
      Closed j (k q)) : Closed j (Exact.query j p asset x ret tail k) := by
  obtain ⟨nat,loc⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨a,ran⟩ := Coverage.local_total (j:=Query.entry p asset) (f:=Query.child p asset)
    loc rfl (by simpa [Query.child,StaticRead.child] using nat)
  unfold Exact.query
  dsimp only
  split
  · exact exception
  split
  · exact rejected
  rw [ran,Option.bind_some]
  split
  next result =>
    obtain ⟨n,val⟩ := Option.isSome_iff_exists.mp result
    exact low (done _ rfl (Query.preserved ran val x ret tail).ledger)
  · exact rejected

end Hence.Market.Exact.Closed
