import FormalEVM.World.WriteSet
import FormalEVM.World.TailLoop

namespace FormalEVM.World.Execution.WriteSet.Tests
open EVM

def allows (code : Bytes) (slots := [0]) (cuts : List Nat := []) :=
  valid code ⟨slots,cuts,16⟩

-- A computed slot is not a proof that a write is in bounds.
example : allows [0x33,0x5f,0x55] = true := by decide
example : allows [0x33,0x60,1,0x55] = false := by decide
example : allows [0x33,0x60,1,0x55] [1] = true := by decide
example : allows [0x33,0x36,0x55] = false := by decide
example : allows [0x33,0x5f,0x5c,0x55] = false := by decide
example : allows [0x33,0x5f,0x5c,0x5f,0x55] = true := by decide
example : allows (List.replicate 6 0x5f ++ [0xf4]) = false := by decide
example : allows (List.replicate 7 0x5f ++ [0xf1,0x5f,0x55]) = true := by decide
example : allows (List.replicate 7 0x5f ++ [0xf1,0x60,1,0x55]) = false := by decide

-- The path reached only by jumping to a cut still has to be checked.
def branch : Bytes := [0x33,0x60,5,0x57,0,0x5b,0x33]
example : allows (branch ++ [0x5f,0x55,0x60,5,0x56]) [0] [5] = true := by decide
example : allows (branch ++ [0x60,1,0x55,0x60,5,0x56]) [0] [5] = false := by decide
example : allows (branch ++ [0x60,1,0x55,0x60,5,0x56]) [0,1] [5] = true := by decide
example : allows (branch ++ [0x5f,0x55,0x60,5,0x56]) [0] [] = false := by decide

def loopOK (code : Bytes) :=
  TailCheck.cyclic code 36 5 20 0 [] && TailCheck.cyclic code 36 5 20 5 []
example : loopOK (branch ++ [0x60,4,0x35,0x60,5,0x56]) = true := by decide
example : loopOK (branch ++ [0x60,5,0x35,0x60,5,0x56]) = false := by decide
example : loopOK (branch ++ [0x36,0x60,5,0x56]) = false := by decide
end FormalEVM.World.Execution.WriteSet.Tests
