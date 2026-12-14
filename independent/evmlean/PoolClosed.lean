import PoolComplete

/-! Extract the observable boundary of a classified pool call. Both token
    images remain installed on success. A failed transfer or an exhausted
    parent frame cannot result in a committed partial update. -/
namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State UInt256 AccountAddress)
open FormalEVM.EVM
open FormalEVM.V1 (Packet)
set_option maxHeartbeats 1300000
set_option maxRecDepth 17000

variable {s : State} {st : Storage.State} {z : DSL.State} {out : Result}
  {cost need pc extra gap x y a b : Nat} {p q : Packet} {coin other : AccountAddress}
  {payload : List Nat} {tail : List UInt256} {done : State → Result → Prop}

def Closed (out : Result) : Prop :=
  match out with
  | .error e => e = .OutOfGass ∨ e = .StaticModeViolation
  | .ok (.revert _ data) => data = .empty
  | .ok (.success t _) => lock t = ⟨0⟩ ∧ Mounted t

theorem oogs (h : out = .error .OutOfGass) : Closed out := by
  rw [h]; exact Or.inl rfl

theorem Denied.closed (h : Denied cost need out) : Closed out := by
  unfold Denied at h
  split at h
  · exact oogs h
  · obtain ⟨_,rfl,_⟩ := h; rfl

theorem Answer.closed {d : Bytes} {post : Storage.State}
    (h : Answer s cost need d post out) (m : Mounted s) (mirror : Slots.Mirror s st)
    (free : (lock s).toNat = 0) : Closed out := by
  unfold Answer at h
  split at h
  · exact oogs h
  · obtain ⟨t,_,rfl,_,_,same,hist⟩ := h
    have zero := (Word.eq_nat (lock s) ⟨0⟩).mpr free
    exact ⟨(sameLock same mirror.existsOwner hist.existsOwner).trans zero,
      m.transport same.env same.other⟩

theorem Settled.closed {d : Bytes} (h : Settled s cost need extra d st out)
    (m : Mounted s) : Closed out := by
  unfold Settled at h
  split at h
  · exact oogs h
  · obtain ⟨u,_,_,rfl,_,_,_,free,same,hu⟩ := h
    have first := m.transport same.env same.other
    have unlocked := first.transport (t:=mark u ⟨0⟩) rfl (markedOther _ _)
    exact ⟨free,unlocked.transport hu.env hu.other⟩

theorem Ready.mounted (h : Ready s p coin other tail) : Mounted (after p coin tail s) := by
  have assets := h.isolated.2.2
  have route := h.route
  generalize s.machineState.pc.toNat = n at route
  generalize p.collect = col at route
  cases route <;> first | exact ⟨h.self,assets.1,assets.2⟩ | exact ⟨h.self,assets.2,assets.1⟩

theorem Schedule.closed (h : Schedule s st cost extra pc p q coin other payload a gap done out)
    (last : ∀ t, done t out → Mounted t → Closed out) : Closed out := by
  unfold Schedule at h
  split at h
  · exact oogs h
  split at h
  · rw [h]; exact Or.inr rfl
  split at h
  · exact oogs h
  obtain ⟨u,t,_,_,_,_,_,trace⟩ := h
  dsimp only [Trace] at trace
  split at trace
  · exact oogs trace
  split at trace
  · exact Denied.closed (cost:=gas (after p coin t u)) (need:=46) trace
  split at trace
  · exact oogs trace
  obtain ⟨v,hv,_,_,_,rest⟩ := trace
  split at rest
  · exact oogs rest
  split at rest
  · exact Denied.closed (cost:=gas (after q other t v)) (need:=46) rest
  split at rest
  · exact oogs rest
  obtain ⟨t,_,same,_,_,finish⟩ := rest
  exact last t finish (hv.mounted.same same)

theorem seed.closed (h : seed s st out) : Closed out := by
  dsimp only [seed] at h
  split at h
  · split at h
    · unfold seedRun at h
      exact h.closed (fun _ r => r.2.closed)
    · exact h.closed
  · exact h.closed

theorem trade.closed {d : DSL.Examples.V1.Direction} {buy : Bool}
    (h : trade s st d buy x y out) : Closed out := by
  dsimp only [trade] at h
  split at h
  · unfold tradeRun at h
    exact h.closed (fun _ r => r.2.closed)
  · exact h.closed

theorem Classified.closed (h : Classified s st z out) (mirror : Slots.Mirror s st)
    (m : Mounted s) : Closed out := by
  rcases h with ⟨_,deny⟩|⟨free,_,⟨_,bad⟩|⟨k,_,_,r⟩⟩
  · exact deny.closed
  · exact bad.closed
  cases k <;> dsimp only [bodyResult] at r
  · exact r.closed
  all_goals first | exact (show Answer _ _ _ _ _ _ from r).closed m mirror free | exact r.closed

end FormalEVM.Bridge.ERC20.Pool
