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
