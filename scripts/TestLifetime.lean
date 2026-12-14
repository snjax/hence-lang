import FormalEVM.ThreePool.Lifetime

namespace TestLifetime
open FormalEVM EVM IR.Auto IR.Auto.Batch.Timed DSL.ThreePool World.Execution

example : Certified ThreePool.init ThreePool.code ThreePool.creationPlan DSL.ThreePool.init
    ThreePool.storage ThreePool.Bounds ThreePool.plan Events.all methods ThreePool.groups
    ThreePool.Ready := ThreePool.certified

example : Lifetime ThreePool.init ThreePool.code ThreePool.creationPlan DSL.ThreePool.init
    ThreePool.storage ThreePool.Bounds ThreePool.plan methods ThreePool.groups ThreePool.Ready := ThreePool.lifetime

-- The next call obtains the real installed code and the constructor's state.
example (a : World.Address) (c : Bytes) (s : Storage.State)
    (p : World.Calls.Ledger Accounts) (op : Opening) :
    let j := Creation.activate a c s p op
    j.ledger.code a = c ∧ j.ledger.state.current a = s.current ∧
    j.ledger.state.original a = s.current ∧ j.ledger.state.transient a 0 = 0 ∧
    j.ledger.state.timestamp = op.timestamp ∧ j.warmSlot = op.warmSlot := by
  simp [Creation.activate, Opening.enter]

example (j : State) (t : Fin modulus) (f : World.Frame) :
    (Invocation.enter ⟨f,some {timestamp := t}⟩ j).ledger.state.timestamp = t := rfl

example (j : State) (f : World.Frame) :
    (Invocation.enter ⟨f,none⟩ j).ledger.state.timestamp = j.ledger.state.timestamp := rfl

-- Mismatched deployment data cannot be projected onto an empty layout.
example (s : Storage.State) (h : s.current 1200 = 1) : ¬ Exact [] s := by
  intro clean
  unfold Exact at clean
  rw [clean] at h
  contradiction

end TestLifetime
