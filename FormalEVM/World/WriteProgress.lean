import FormalEVM.World.TailCheck

namespace FormalEVM.World.Execution.WriteSet
open EVM.TailCheck

/-- A write-set analysis may forget every known stack word after reading
    calldata length or transient storage. The forgotten values have no
    constraints; both exceptional exits and normal continuation are covered. -/
theorem special {p : Process} {k : Nat → Stack → Bool}
    (op : ((image p)[p.cpu.pc]?.getD 0).toNat = 0x36 ∨
          ((image p)[p.cpu.pc]?.getD 0).toNat = 0x5c)
    (ok : k (p.cpu.pc + 1) [] = true) : Tail.After p k (step p) := by
  have forget (cost : Nat) (stack : List Nat) (j : State) :
      Tail.After p k (advance p cost 0 ⟨p.cpu.pc+1,stack,p.cpu.memory⟩ j) := by
    unfold advance
    split
    · trivial
    exact ⟨rfl,[],ok,by simp [Fits]⟩
  rw [step,EVM.Storage.step,EVM.step]
  dsimp only
  rcases op with size | load
  · rw [size]
    exact forget 2 ((Pure.input p.env).data.length :: p.cpu.stack) _
  rw [load]
  change Tail.After p k (extra p)
  rw [extra]
  dsimp only
  rw [load]
  cases p.cpu.stack with
  | nil => exact True.intro
  | cons key rest =>
    exact forget 100 (p.journal.ledger.state.transient p.env.owner key :: rest) p.journal

end FormalEVM.World.Execution.WriteSet
