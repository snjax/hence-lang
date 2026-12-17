import FormalEVM.IR.Auto.FlowBound
import FormalEVM.IR.Auto.OffsetFlow

/-! JUMPI after a write to memory. LOG0 and LOG1 must both see the
original word. Byte 7 looks like JUMPDEST but belongs to PUSH1. -/
namespace TestMemoryBranch
open FormalEVM EVM IR.Auto FrameProof

private def code : Bytes :=
  [0x52,0x57,0x59,0x5f,0xa0,0x00,0x60,0x5b,0x5b,0x59,0x5f,0xa1,0x00]

private def path (dest : Nat) : MemoryPath :=
  [.step .mstore,
   .branch dest [.step (.next .label), .step .msize, .step (.next .zero), .step (.log 1)],
   .step .msize, .step (.next .zero), .step (.log 0)]

private def checked (c : Bytes) (dest : Nat) :=
  MemoryPath.check c (jumpdests c) false false (path dest) 0

example : checked code 8 = true := by decide +kernel
example : Offset.memory code (jumpdests code) false false (path 8) 0 = true := by native_decide
example : checked (code.set 4 0xa1) 8 = false := by decide +kernel
example : checked (code.set 11 0xa0) 8 = false := by decide +kernel
example : checked code 7 = false := by decide +kernel
example : checked (code.set 1 0x56) 8 = false := by decide +kernel

private def emits (dest flag : Nat) (topics : List Nat) :=
  MemoryPath.eval (fun _ => 0) ⟨[],0⟩ {} 0 {}
    (fun rev t => rev = false ∧ t.logs = [⟨0,topics,EVM.write 32 42⟩])
    (path 8) [0,42,dest,flag,3] {} []

example : emits 8 0 [] := by
  simp [emits, path, MemoryPath.eval, MemoryPath.evalBranch, EmitOp.eval,
    WP.Op.exec, recordLog, payload]
example : emits 8 11 [3] := by
  simp [emits, path, MemoryPath.eval, MemoryPath.evalBranch, EmitOp.eval,
    WP.Op.exec, recordLog, payload]
example : ¬ emits 8 11 [] := by
  simp [emits, path, MemoryPath.eval, MemoryPath.evalBranch, EmitOp.eval,
    WP.Op.exec, recordLog, payload]
example : ¬ emits 7 11 [3] := by
  simp [emits, path, MemoryPath.eval, MemoryPath.evalBranch, EmitOp.eval]

-- The more expensive continuation includes the JUMPDEST and an extra topic.
example : MemoryPath.limit 0 (path 8) = 6 + 10 + (1 + 2 + 2 + 750 + 256) := rfl

-- The first branch's jump may itself branch. Debit the maximum on either arm.
private def nested : MemoryPath :=
  [.branch 3 [.step (.next .label), .branch 6 [.step (.next .label)]], .step .store]
example : MemoryPath.check [87,85,0,91,87,0,91,0] [3,6] false false nested 0 = true := rfl
example : MemoryPath.check [87,85,0,91,87,0,91,1] [3,6] false false nested 0 = false := rfl
example : MemoryPath.limit 0 nested = 10 + 22100 := rfl
-- A store on the fall-through alone cannot establish a mandatory write.
#guard !(Flow.memory nested).forcesWrite

end TestMemoryBranch
