import Hence.IR.Auto.Batch.ReadForecast

namespace Hence.IR.Auto.Batch.Timed.Calls.ReadForecast
open DSL.Fixed

private theorem required {p : Prop} [Decidable p] (h : p) :
    (if ok : p then some (PLift.up ok) else none) = some (PLift.up h) := by simp [h]

private theorem available {α β : Type} {o : Option α} {k : α → Option β} {x : α}
    (hit : o = some x) (tail : ∃ a, k x = some a) : ∃ a, o.bind k = some a := by
  rw [hit]
  exact tail

/-- A recognized operation on the designated leaf always has a forecast.
The cap is sufficient for the refusal branch. A forecast may predict a
refusal, so this statement alone does not imply a successful query. -/
theorem leaf_total {σ Scope : Type} {peer : ReadPeer Scope} {oracle : MoveForecast.Oracle peer}
    {token owner : World.Address} {ledger : DSL.State} (valid : oracle.valid ledger)
    {q : Request} (v : q.method.view = true) (target : q.target = token.val)
    (called : q.method ∈ peer.headers) (cap : 2048 ≤ peer.profile.cap)
    (hit : (oracle.step owner ledger q valid).isSome = true) :
    ∃ a, (leaf (σ:=σ) oracle token owner ledger valid).read q v = some a := by
  obtain ⟨⟨r,w,agree⟩,ok⟩ := Option.isSome_iff_exists.mp hit
  unfold leaf
  dsimp only
  apply available (required target)
  apply available (required called)
  apply available ok
  dsimp only
  split
  · exact ⟨_,rfl⟩
  · apply available (required cap)
    exact ⟨_,rfl⟩

end Hence.IR.Auto.Batch.Timed.Calls.ReadForecast
