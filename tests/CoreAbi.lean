import Hence.Core.Exec.Abi

/-! The encoding of the model against `abi.encode` of solc 0.8.36. Each list has the words that the
compiler returned for the same values. The letters of a text run through the alphabet again and again. -/
namespace Hence.Core.Abi.Tests
open Spec EVM

def letters (n : Nat) : List Nat := (List.range n).map fun i => 97 + i%26
def named (n : Nat) : Slot := ⟨"",.text n,.string,none⟩
def words (ws : List Nat) : Bytes := ws.flatMap (write 32)
def one (n : Nat) : Bytes := encode [named n] [pack (letters n)]

example : one 0 = words [0x20,0] := by native_decide
example : one 1 = words [0x20,1,
    0x6100000000000000000000000000000000000000000000000000000000000000] := by native_decide
example : one 31 = words [0x20,31,
    0x6162636465666768696a6b6c6d6e6f707172737475767778797a616263646500] := by native_decide
example : one 32 = words [0x20,32,
    0x6162636465666768696a6b6c6d6e6f707172737475767778797a616263646566] := by native_decide
example : one 33 = words [0x20,33,
    0x6162636465666768696a6b6c6d6e6f707172737475767778797a616263646566,
    0x6700000000000000000000000000000000000000000000000000000000000000] := by native_decide

/-- A number, a text, an array of two numbers, another text and a flag. -/
example : encode [⟨"",.uint,.uint 256,none⟩,named 33,⟨"",.uint,.uint 256,some 2⟩,named 1,⟨"",.bool,.bool,none⟩]
    [7,pack (letters 33),1,2,pack (letters 1),1] = words [7,0xc0,1,2,0x120,1,0x21,
      0x6162636465666768696a6b6c6d6e6f707172737475767778797a616263646566,
      0x6700000000000000000000000000000000000000000000000000000000000000,1,
      0x6100000000000000000000000000000000000000000000000000000000000000] := by native_decide

/-! Other lengths and other fillings are different answers. -/
example : one 31 ≠ words [0x20,32,
    0x6162636465666768696a6b6c6d6e6f707172737475767778797a616263646500] := by native_decide
example : one 31 ≠ words [0x20,31,
    0x6162636465666768696a6b6c6d6e6f707172737475767778797a616263646501] := by native_decide

/-- What a contract reads has static types. An array of texts would have positions of its own. -/
example : Slot.static (named 3) = false ∧ Slot.sent (named 3) = true ∧
    Slot.sent {named 3 with count := some 2} = false := by decide

end Hence.Core.Abi.Tests
