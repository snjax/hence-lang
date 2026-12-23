import Hence.World.ExecutionPath

namespace Hence.World.Execution
open Calls

variable {p : Process} {a : Outcome} {t : Call}

private theorem parsed_opcode {op : UInt8} {xs : List Nat} {m : Message}
    (h : parse op xs = .call m) :
    op.toNat = 0xf1 ∨ op.toNat = 0xf4 ∨ op.toNat = 0xfa := by
  unfold parse at h
  split at h <;> first | contradiction | simp_all

theorem step_enter [H : EVM.Hash] (h : beginCall p = .entered t) : step p = .enter t := by
  have tag : ((image p)[p.cpu.pc]?.getD 0).toNat = 0xf1 ∨
      ((image p)[p.cpu.pc]?.getD 0).toNat = 0xf4 ∨
      ((image p)[p.cpu.pc]?.getD 0).toNat = 0xfa := parsed_opcode (entered h).opcode
  rcases tag with tag | tag | tag <;>
    (rw [step,EVM.Storage.step,EVM.step]
     dsimp only
     rw [tag]
     change extra p = .enter t
     rw [extra]
     dsimp only
     rw [tag,h] <;> rfl)

theorem child_gas (h : beginCall p = .entered t) : t.child.gas < p.env.gas := by
  have cost := (Calls.gas h).1
  have fee : stipend t.msg < overhead p t.msg := by
    unfold stipend overhead
    dsimp only
    split <;> split <;> omega
  omega

theorem Path.enter [H : EVM.Hash] (h : beginCall p = .entered t) (body : run t.entry t.child = some a)
    (metered : a.gasLeft ≤ t.child.gas) : Path p (resume t a) := by
  intro j b tail
  unfold eval at *
  unfold run at body
  split at body
  · contradiction
  next native =>
    have more := drive_more body (show t.child.gas + 1 ≤ p.env.gas from child_gas h)
    have less : (resume t a).env.gas < p.env.gas := decrease h (a := a) metered
    rw [drive,step_enter h]
    simp only [ite_eq_right native,more]
    exact drive_more tail less

end Hence.World.Execution
