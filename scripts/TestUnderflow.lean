import FormalEVM.EVM.InstructionSet

/- Every insufficient depth must fault, including the case where the first
   operand is present. Extensions must still reach their own dispatchers. -/
open FormalEVM.EVM

private def testDepth (arity : Nat) (op : UInt8) : Bool :=
  (List.range arity).all fun n =>
    match step [op] ⟨[],0⟩ {stack := List.replicate n 0} with
    | .exception => true
    | _ => false

#guard [0x15,0x19,0x35,0x50,0x51,0x56].all (testDepth 1)
#guard [0x01,0x02,0x03,0x04,0x06,0x10,0x11,0x12,0x13,0x14,0x16,0x17,0x18,0x1a,0x1b,0x1c,
        0x52,0x57,0xf3,0xfd].all (testDepth 2)
#guard [0x09,0x39].all (testDepth 3)
#guard (List.range 16).all fun n =>
  testDepth (n+1) (0x80+n.toUInt8) && testDepth (n+2) (0x90+n.toUInt8)

-- Ordered two's complement words from the minimum to the maximum. Test
-- both operand orders, strict equality and preservation of the stack tail.
private def ordered : List Nat :=
  [2^255, 2^255 + 1, modulus - 2, modulus - 1, 0, 1, 32, 2^255 - 2, 2^255 - 1]

private def comparison (op : UInt8) (x y expected : Nat) : Bool :=
  match step [op] ⟨[],0⟩ {stack := [x,y,128], memory := [17]} with
  | .next 3 f => f.pc == 1 && f.stack == [expected,128] && f.memory == [17]
  | _ => false

#guard ordered.zipIdx.all fun (x,i) => ordered.zipIdx.all fun (y,j) =>
  comparison 0x12 x y (flag (i < j)) && comparison 0x13 x y (flag (i > j)) &&
  comparison 0x10 x y (flag (x < y)) && comparison 0x11 x y (flag (x > y))
#guard [0x12,0x13].all fun op =>
  run [0x5f,0x5f,op] ⟨[],0⟩ 6 == .exception &&
  run [0x5f,0x5f,op] ⟨[],0⟩ 7 == .done false [] 0

#guard run [0x5f,0x01] ⟨[],0⟩ 100 == .exception
#guard run [0x5f,0x5f,0x01] ⟨[],0⟩ 100 == .done false [] 93
#guard (Storage.run [0x5f,0x52] ⟨[],0⟩ {} 100 {}).1 == .exception
#guard [0x20,0x33,0x54,0x55,0x5c,0x5d,0xa0,0xf1,0xfa,0x41].all fun op =>
  run [op] ⟨[],0⟩ 100 == .unsupported
#guard [0,1,100000].all fun g =>
  run [0xfe] ⟨[],0⟩ g == .exception && run [0x5f,0xfe,0x00] ⟨[],0⟩ g == .exception
#guard run [0x60,0xfe] ⟨[],0⟩ 3 == .done false [] 0
#guard (Storage.run [0x5f,0x54] ⟨[],0⟩ {} 3000 {}).1 == .done false [] 898

-- Check that extensions still fall through, and that no supported opcode
-- was omitted from the table when generating the empty-stack outcome.
#guard (List.range 256).all fun op =>
  let actual := match Storage.step [op.toUInt8] ⟨[],0⟩ {} {} {} with
    | .unsupported => false
    | _ => true
  actual == supported op
#guard !(supported 0xf1 || supported 0xfa || supported 0x5c || supported 0x5d)
