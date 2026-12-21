import Hence.EVM.TailCheck

/-! Test the method-body checker directly on bytecode. -/
namespace Hence.EVM.TailCheck.Tests

-- A one-byte extension of the highest load address must fail.
example : check [0x60,4,0x35] 36 3 0 [] = true := by decide
example : check [0x60,5,0x35] 36 3 0 [] = false := by decide
example : check [0x5f,0x35] 32 3 0 [] = true := by decide
example : check [0x5f,0x35] 31 3 0 [] = false := by decide
example : check [0x35] 36 3 0 [some 4] = true := by decide
example : check [0x35] 36 3 0 [none] = false := by decide
example : check [0x36] 36 3 0 [] = false := by decide
example : check [0x37] 36 3 0 [] = false := by decide
-- TLOAD is modeled and leaves an unknown word. It cannot bound a calldata read.
example : check [0x5c] 36 3 0 [] = true := by decide
example : check [0x5c,0x35] 36 3 0 [some 4] = false := by decide
example : check [0xf4] 36 3 0 [] = false := by decide

-- Skip immediate bytes and unreachable instructions.
example : check [0x61,0x36,0x37,0x50,0] 0 3 0 [] = true := by decide
example : check [0x60,4,0x56,0x36,0x5b,0] 0 4 0 [] = true := by decide
-- Reject a tail read in either successor of the conditional jump.
example : check [0x33,0x60,5,0x57,0x36,0x5b,0] 36 12 0 [] = false := by decide
example : check [0x33,0x60,5,0x57,0,0x5b,0x36] 36 12 0 [] = false := by decide
example : check [0x33,0x60,5,0x57,0,0x5b,0] 36 12 0 [] = true := by decide
example : check [0x33,0x56] 36 12 0 [] = false := by decide
example : check [0x5b,0x5f,0x56] 36 12 0 [] = false := by decide

-- Track the literal across either operation with arbitrary surroundings.
example : check [0x60,4,0x33,0x90,0x35] 36 6 0 [] = true := by decide
example : check [0x60,4,0x33,0x81,0x35] 36 6 0 [] = true := by decide
example : check [0x60,4,0x33,0x80,0x35] 36 6 0 [] = false := by decide
example : check [0x60,4,0x33,0x90,0x50,0x35] 36 8 0 [] = false := by decide
example : check [0x60,4,0x5f,0x5f,0x52,0x35] 36 8 0 [] = true := by decide

-- MCOPY pops three words. The remaining literal controls a later read.
example : check [0x5e,0x35] 36 3 0 [none,none,none,some 4] = true := by decide
example : check [0x5e,0x35] 36 3 0 [none,none,none,some 5] = false := by decide

end Hence.EVM.TailCheck.Tests
