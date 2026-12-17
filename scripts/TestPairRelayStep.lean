import FormalEVM.IR.Auto.Batch.PairRelayStep

namespace TestPairRelayStep
open FormalEVM EVM IR.Auto IR.Auto.Batch PairProxy World.Execution Proof.Account.Proxy
open ServiceReplay ProxyJournal
variable {α β : Type} {left : Model α} {right : Model β} {extend : α → β}
  {d : Config} {j : State} {f : World.Frame} {r : Route} {o : Outcome}
  {live : LP.Scope} {z : Sum α β}

-- Switching implementations is never justified by a normal delegate receipt.
example (selected : Selected left right d j f live z)
    (ordinary : EVM.read 4 f.data ≠ Proof.Account.Proxy.selector)
    (routed : route d j f = some r) (pre : Tracks left right live z (project j f.owner)) :
    ∃ u, Change left right extend d ⟨j,f,r.result d j f,true⟩ z u ∧
      Tracks left right live u (project (r.result d j f).pending f.owner) := by
  fail_if_success exact selected.next (r := .admin) ordinary routed pre
  fail_if_success exact selected.next (keep := false) ordinary routed pre
  exact selected.next ordinary routed pre

-- A nested caller can discard the complete transition. The speculative state
-- must still be certified, but cannot replace the pre-state in the next call.
example (selected : Selected left right d j f live z)
    (routed : route d j f = some (.delegated o))
    (pre : Tracks left right live z (project j f.owner)) :
    let q : RecordedCall := ⟨j,f,ProxyJournal.relay d j f o,false⟩
    ∃ u, Change left right extend d q z u ∧ Tracks left right live u q.atExit ∧
      Tracks left right live z q.after := by
  fail_if_success exact selected.settle (keep := true) (entered routed).1 routed pre
  exact selected.settle (keep := false) (entered routed).1 routed pre

-- The post-child gas check can invalidate even a successful child.
example (routed : route d j f = some (.delegated o)) (ok : o.exit.success = true)
    (short : (resume (ticket d j f) o).env.gas < 20) :
    (ProxyJournal.relay d j f o).pending = j := by
  rcases ordinaryResult (entered routed).1 routed with ⟨_,back⟩ | ⟨_,eq,paid⟩
  · exact back
  cases eq
  simp only [ProxyJournal.relay,ok,ite_true,accepted,short] at paid
  contradiction

end TestPairRelayStep
