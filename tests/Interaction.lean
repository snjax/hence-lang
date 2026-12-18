import FormalEVM.IR.Interaction

namespace FormalEVM.IR.FixedEntry.Interaction.Tests
open EVM

def guarded (body : Bytes) (gate := true) := check body 36 gate 96 0 [] {}
def acquire : Bytes := [0x60,1,0x5f,0x5d]
def release : Bytes := [0x5f,0x5f,0x5d]
def write : Bytes := [0x60,1,0x5f,0x55]
def send : Bytes := List.replicate 7 0x5f ++ [0xf1,0x50]
def query : Bytes := List.replicate 6 0x5f ++ [0xfa,0x50]

example : guarded write false = true := by decide
example : guarded (release ++ write) = true := by decide
example : guarded (query ++ query) = true := by decide
example : guarded (acquire ++ send ++ write ++ release) = true := by decide
example : guarded (acquire ++ write ++ query ++ release) = true := by decide
example : guarded (acquire ++ [0x5f,0x5f,0xfd]) = true := by decide
example : guarded (acquire ++ send ++ release) false = false := by decide
example : guarded (acquire ++ send) = false := by decide
example : guarded (acquire ++ release ++ send) = false := by decide
example : guarded (acquire ++ acquire ++ release) = false := by decide
example : guarded (query ++ write) = false := by decide
example : guarded (write ++ query) = false := by decide
example : guarded (query ++ acquire ++ release) = false := by decide
example : guarded (write ++ send) = false := by decide
example : guarded [0x60,1,0x60,1,0x5d] = false := by decide
example : guarded [0x60,2,0x5f,0x5d] = false := by decide
example : guarded [0x33,0x5f,0x5d] = false := by decide
example : guarded [0x5f,0x5c] = false := by decide
example : guarded (acquire ++ [0x5f,0x5f,0xf3]) = false := by decide
-- Only the taken branch leaks the lock.
example : guarded (acquire ++ [0x33,0x60,12,0x57] ++ release ++ [0,0x5b,0]) = false := by decide
end FormalEVM.IR.FixedEntry.Interaction.Tests
