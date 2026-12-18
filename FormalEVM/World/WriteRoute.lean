import FormalEVM.World.GateFrame

namespace FormalEVM.World.Execution.WriteSet
open Calls

/-- A non-delegating call that re-enters the pool's storage executes the
    pool's code. The exclusion uses the actual instruction at the parent PC. -/
theorem route {pool : Address} {p : Process} {t : Call}
    (move : step p = .enter t) (safe : (image p)[p.cpu.pc]?.getD 0 ≠ (0xf4 : UInt8))
    (own : p.env.owner = pool) (enters : t.child.owner = pool) : t.child.codeAt = pool := by
  subst pool
  have call := entered (entered_step move)
  have plain : t.msg.kind ≠ .delegateCall := by
    have parsed := call.opcode
    unfold parse at parsed
    split at parsed <;> try contradiction
    · simp [← Parsed.call.inj parsed]
    · exact (safe (UInt8.toNat_inj.mp (by assumption))).elim
    · simp [← Parsed.call.inj parsed]
  have dispatch := call.dispatch
  cases k : t.msg.kind <;> rw [k] at dispatch <;> simp only [Frame.child] at dispatch
  · split at dispatch <;> try contradiction
    rw [← Option.some.inj dispatch] at enters ⊢
    exact enters
  · rw [← Option.some.inj dispatch] at enters ⊢
    exact enters
  · contradiction

end FormalEVM.World.Execution.WriteSet
