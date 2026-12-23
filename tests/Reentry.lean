import Hence.IR.Auto.Remote.Publication
import Hence.World.Reentry
import Hence.World.WriteSet

/-! Reentry is about the owner of a strict descendant on the stack.
    Check the closed graph over actual EVM opcodes, not selector names. -/
namespace Hence.World.Execution.Coverage
open Direct

private def pool : Address := ⟨1023,by decide⟩
private def a : Address := ⟨1024,by decide⟩
private def b : Address := ⟨1025,by decide⟩
private def toPeer (op : UInt8) (low : UInt8) : Bytes :=
  (if op == 0xf1 then [0x5f] else []) ++ [0x5f,0x5f,0x5f,0x5f,0x61,4,low,0x5a,op,0]
private def client := toPeer 0xf1 0
private def leaf : Bytes := [0x60,1,0x5f,0x52,0x60,32,0x5f,0xf3]
private def peers (next : Bytes) := [(a,next),(b,leaf)]
private def back : Bytes := [0x5f,0x5f,0x5f,0x5f,0x61,3,255,0x5a,0xfa,0]
private def dynamicTarget : Bytes := [0x5f,0x5f,0x5f,0x5f,0x5f,0x33,0x5a,0xf1,0]

-- A closed graph alone does not rule out a CALL to the owner's address.
example : graph client [(a,client)] = true := by native_decide
example : isolated a client [(a,client)] = false := by native_decide
example : isolated pool client (peers (toPeer 0xfa 1)) = true := by native_decide
example : graph client (peers (toPeer 0xf4 1)) = true := by native_decide
example : graph (toPeer 0xf4 0) (peers leaf) = false := by native_decide
example : graph client (peers back) = false := by native_decide
example : graph client (peers dynamicTarget) = false := by native_decide
example : graph client [(a,toPeer 0xf1 1),(b,dynamicTarget)] = false := by native_decide
example : graph client [(a,toPeer 0xf1 1),(b,back)] = false := by native_decide
example : isolated pool client ((pool,leaf) :: peers back) = false := by native_decide
example : graph client [(a,toPeer 0xfa 1)] = false := by native_decide
example : graph client [(a,[0x62,0xf4,0xfa,0xf1,0])] = true := by native_decide
example : clearOnly [0x5f,0x5f,0x5d,0] = true := by native_decide
example : clearOnly [0x60,1,0x5f,0x5d,0] = false := by native_decide
example : scan (fun op => op != 0x5c) 0 [0x60,0x5c,0] = true := by native_decide
example : scan (fun op => op != 0x5c) 0 [0x5f,0x5c,0] = false := by native_decide
end Hence.World.Execution.Coverage

namespace Hence.World.Execution.WriteSet
-- A computed JUMP must cover every valid destination. Stack values from
-- before the jump cannot justify an SSTORE at a join.
private def dyn : Bytes := [0x33,0x56,0x5b,0x60,1,0x55,0,0x5b,0x60,2,0x55,0]
example : valid dyn ⟨[1,2],[2,7],20⟩ = true := by native_decide
example : valid dyn ⟨[1,2],[2],20⟩ = false := by native_decide
example : valid dyn ⟨[1],[2,7],20⟩ = false := by native_decide
example : valid [0x60,1,0x33,0x56,0x5b,0x55,0] ⟨[1],[4],20⟩ = false := by native_decide
-- SSTORE followed by REVERT still invalidates a stable prefix.
private def rolledBack : Bytes := [0x60,1,0x5f,0x55,0x5f,0x5f,0xfd]
example : valid rolledBack ⟨[],[],16⟩ = false := by native_decide
example : valid rolledBack ⟨[0],[],16⟩ = true := by native_decide
end Hence.World.Execution.WriteSet

namespace Hence.IR.Auto.Surface
private def reads : List (FieldRead Nat) := [⟨"values",2,.uint,some 3,fun s k => s+k⟩]
example : separateReads reads [0,1,5] = true := by native_decide
example : separateReads reads [2] = false := by native_decide
example : separateReads reads [4] = false := by native_decide
end Hence.IR.Auto.Surface
