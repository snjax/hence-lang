import FormalEVM.World.GateFrame

namespace FormalEVM.World.Execution.WriteSet
open Calls
set_option maxHeartbeats 600000

/-- The storage machine changes a word only when SSTORE names it.
    This includes log emission and the warm-slot transition of SLOAD. -/
theorem storage {c i e f s g guard cpu out key}
    (move : EVM.Storage.step c i e f s = .next g guard cpu out)
    (safe : c[f.pc]?.getD 0 = (0x55 : UInt8) → ∀ ys, f.stack ≠ key :: ys) :
    out.current key = s.current key := by
  unfold EVM.Storage.step at move
  split at move <;> try contradiction
  · cases move; rfl
  unfold EVM.Storage.extra at move
  dsimp only at move
  split at move <;> try contradiction
  all_goals try cases move; rfl
  · split at move <;> try contradiction
    cases move
    apply EVM.Storage.State.store_other
    intro same
    subst key
    exact safe (UInt8.toNat_inj.mp (by assumption)) _ (by assumption)
  split at move <;> try contradiction
  split at move <;> try contradiction
  split at move <;> try contradiction
  cases move; rfl

private theorem extra_current {p q : Process} (h : extra p = .next q) :
    q.journal.ledger.state.current = p.journal.ledger.state.current := by
  unfold extra at h
  dsimp only at h
  split at h <;> try contradiction
  all_goals try simp only [copy, advance] at h
  all_goals repeat' (split at h <;> try contradiction)
  all_goals cases h <;> try rfl
  have refused : beginCall p = .refused q := by assumption
  unfold beginCall at refused
  dsimp only at refused
  split at refused <;> try contradiction
  simp only [invoke] at refused
  repeat' (split at refused <;> try contradiction)
  cases refused; rfl

/-- A local continuation preserves every persistent word outside the
    SSTORE destination. Entered calls are handled by the call-tree proof. -/
theorem current {p q : Process} {key : Nat} (move : step p = .next q)
    (safe : (image p)[p.cpu.pc]?.getD 0 = (0x55 : UInt8) → ∀ ys, p.cpu.stack ≠ key :: ys) :
    q.journal.ledger.state.current p.env.owner key = p.journal.ledger.state.current p.env.owner key := by
  unfold step at move
  split at move <;> try contradiction
  · next _ _ _ s path =>
    unfold advance at move
    split at move <;> try contradiction
    cases move
    simpa only [patch, ite_true, project] using storage path safe
  · split at move <;> contradiction
  · rw [extra_current move]

end FormalEVM.World.Execution.WriteSet
