import FormalEVM.World.NetworkFrame

namespace FormalEVM.World.Execution.NetworkFrame.Tests

private def a : Address := ⟨1024,by decide⟩
private def b : Address := ⟨1025,by decide⟩
private def toPeer (op : UInt8) (low : UInt8) : Bytes :=
  (if op == 0xf1 then [0x5f] else []) ++ [0x5f,0x5f,0x5f,0x5f,0x61,4,low,0x5a,op,0]
private def client := toPeer 0xf1 0
private def leaf : Bytes := [0x60,1,0x60,2,0x55,0x5f,0x5f,0xfd]
private def peers (next : Bytes) := [(a,next),(b,leaf)]
private def slots : Writes := [(a,[]),(b,[2])]

-- A failed leaf's transiently observed SSTORE still has to be declared.
example : Guarantee client (peers (toPeer 0xf1 1)) [] slots :=
  sound (order := [a,b]) (by decide +kernel)
example : valid client (peers (toPeer 0xf1 1)) [] [] [a,b] = false := by native_decide
example : valid client (peers (toPeer 0xf1 1)) [] [(a,[2])] [a,b] = false := by native_decide
example : valid client (peers (toPeer 0xf1 1)) [] slots [b,a] = false := by native_decide
example : valid client (peers (toPeer 0xfa 1)) [] slots [a,b] = true := by native_decide

-- Direct.graph alone admits delegation and cycles inside the component.
example : Coverage.Direct.graph client (peers (toPeer 0xf4 1)) = true := by native_decide
example : valid client (peers (toPeer 0xf4 1)) [] slots [a,b] = false := by native_decide
example : Coverage.Direct.graph client (peers (toPeer 0xf1 0)) = true := by native_decide
example : valid client (peers (toPeer 0xf1 0)) [] slots [a,b] = false := by native_decide
private def cycle := [(a,toPeer 0xf1 1),(b,toPeer 0xfa 0)]
example : valid client cycle [] slots [a,b] = false := by native_decide
example : valid client cycle [] slots [b,a] = false := by native_decide
example : valid client cycle [] slots [] = false := by native_decide
example : valid client (peers (toPeer 0xf1 2)) [] slots [a,b] = false := by native_decide
example : valid client (peers [0x5f,0x33,0x55,0]) [] slots [a,b] = false := by native_decide
example : valid client (peers [0x62,0xf4,0xfa,0xf1,0]) [] slots [a,b] = true := by native_decide

end FormalEVM.World.Execution.NetworkFrame.Tests
