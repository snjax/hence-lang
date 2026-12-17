import FormalEVM.IR.Auto.FlowBound
import FormalEVM.IR.Auto.OffsetFlow

/-! DUP1 NOT selects the fall-through only for a full word of ones.
The jump destination receives the original word, not its complement. -/
namespace TestEmitInv
open FormalEVM EVM IR.Auto FrameProof

private def code : Bytes := [0x80,0x19,0x60,6,0x57,0x00,0x5b,0x5f,0x55,0x00]

private def path : MemoryPath :=
  [.step (.dup 1), .step .inv, .step (.next (.push 1 6)),
   .branch 6 [.step (.next .label), .step (.next .zero), .step .store]]

#guard MemoryPath.check code (jumpdests code) false false path 0
#guard Offset.memory code (jumpdests code) false false path 0
#guard !(MemoryPath.check (code.set 1 0x18) (jumpdests code) false false path 0)
#guard !(Offset.memory (code.set 1 0x15) (jumpdests code) false false path 0)
#guard MemoryPath.limit 0 path == 3 + 3 + 3 + 10 + 1 + 2 + 22100
#guard ReadMemory.safe .inv && ReadMemory.charge 0 .inv == 3

private def updated (word : Nat) (touched : Bool) (value : Nat) : Prop :=
  MemoryPath.eval (fun _ => 0) ⟨[],0⟩ {} 0 {}
    (fun rev t => rev = false ∧ t.warm 0 = touched ∧ t.current 0 = value)
    path [word] {} []

example : updated (modulus - 1) false 0 ∧ updated (modulus - 2) true (modulus - 2) ∧
    updated 0 true 0 := by
  simp [updated, path, MemoryPath.eval, MemoryPath.evalBranch, EmitOp.eval,
    WP.Op.exec, Storage.State.store, Storage.State.touch, modulus]

example : ¬ EmitOp.inv.eval (fun _ => 0) ⟨[],0⟩ {} 0 (fun _ _ _ => True) [] {} [] := by
  simp [EmitOp.eval]

end TestEmitInv
