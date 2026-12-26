import Hence.Core.Exec.Run

/-! A compiler puts the answer of a call behind the answer before it and then subtracts the address again. The place of the
second answer depends on the length of the first one, and still the difference is a length that can be compared. -/

open Hence.Core.Exec

private def first : W := .bin .add (.lit 128) (.bin .and (.bin .add (.size (.reply 1)) (.lit 31)) (.lit (2^256-32)))
private def second : W := .size (.reply 2)

example : (W.bin .sub (.bin .add first second) first).cancel = second := by decide
example : (W.bin .sub (.bin .add second first) first).cancel = second := by decide
example : (W.bin .sub (.bin .add (.bin .add first (.lit 64)) second) (.bin .add first (.lit 64))).cancel = second := by decide
example : (W.bin .sub (.bin .add (.bin .add first second) .caller) first).cancel = .bin .add second .caller := by decide
example : ((W.bin .slt (W.bin .sub (.bin .add first second) first).cancel (.lit 32)).resolve []) = .bin .lt second (.lit 32) := by decide

/-! What isn't there stays, and a term goes only once. -/
example : (W.bin .sub (.bin .add first second) .caller).cancel = .bin .sub (.bin .add first second) .caller := by decide
example : (W.bin .sub first (.bin .add first second)).cancel = .bin .sub first (.bin .add first second) := by decide
example : (W.bin .sub (.bin .add (.bin .add second second) .caller) second).cancel = .bin .add second .caller := by decide
example : (W.bin .sub (.bin .add first second) (.bin .add first (.lit 1))).cancel = .bin .sub (.bin .add first second) (.bin .add first (.lit 1)) := by decide

/-! A choice without a jump. Vyper takes the smaller one of 32 and the length of the answer this way. -/

private def long : W := .un .iszero (.bin .lt second (.lit 33))

example : (W.bin .xor (.bin .mul long (.bin .xor (.lit 32) second)) second).jumpless [] = .ite long (.lit 32) second := by decide
example : (W.bin .xor second (.bin .mul (.bin .xor (.lit 32) second) long)).jumpless [] = .ite long (.lit 32) second := by decide
example : (W.bin .xor (.bin .mul long (.bin .xor second (.lit 32))) second).jumpless [] = .ite long (.lit 32) second := by decide
example : (W.bin .xor (.var 7) second).jumpless [.name 7 (.bin .mul long (.bin .xor (.lit 32) second))] = .ite long (.lit 32) second := by decide
-- the factor has to be zero or one, and the word has to be one of the two
example : (W.bin .xor (.bin .mul .value (.bin .xor (.lit 32) second)) second).jumpless [] = .bin .xor (.bin .mul .value (.bin .xor (.lit 32) second)) second := by decide
example : (W.bin .xor (.bin .mul long (.bin .xor (.lit 32) second)) .caller).jumpless [] = .bin .xor (.bin .mul long (.bin .xor (.lit 32) second)) .caller := by decide
