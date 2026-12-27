import Hence.Core.Exec.Run
import Hence.Core.Sound.Machine
import Hence.Core.Sound.Open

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

/-! To allocate space for a reply, solc via IR rounds its length up to whole words, adds a length
word, then rounds up again. The next store may start exactly at the end of that allocation. -/
private def aligned (n : W) (extra : Nat) : W :=
  .bin .and (.lit (2^256 - 32)) (.bin .add n (.lit extra))
private def allocation := aligned (aligned second 31) 63

example : Space.fore [] (some allocation,128) (some second) 160 0 = some 0 := by decide
-- Starting one byte earlier may touch the reply. An unrelated length cannot justify the store either.
example : Space.fore [] (some allocation,127) (some second) 160 0 = none := by decide
example : Space.fore [] (some allocation,128) (some (.size (.reply 1))) 160 0 = none := by decide
-- With unrestricted input, even the first addition might wrap.
example : alignment [] (some .value) 8 (aligned (aligned .value 31) 63) = none := by decide

/-! The allocation check in solc via IR runs before RETURNDATACOPY. A callee that paid for
its memory cannot make this pointer too large. A foreign callee in the open model can. -/
section
open Hence
open Hence.Core.Sound Hence.Core.Open
open World World.Calls World.Execution

private def align32 (n : Nat) := n &&& (2^256 - 32)
private def nextPtr (n : Nat) := 128 + align32 (63 + align32 (31+n))

example (n : Nat) (paid : EVM.memCost n < 2^64) : nextPtr n < 2^64 := by
  have := length_short paid
  have a : align32 (31+n) ≤ 31+n := Nat.and_le_left
  have b : align32 (63 + align32 (31+n)) ≤ 63 + align32 (31+n) := Nat.and_le_left
  unfold nextPtr
  omega

example [EVM.Hash] (cs : List Core.Child) (asked : List EVM.Bytes)
    (r : Ours) (j : State) (f : Frame) (foreign : ∀ c, (f.owner,c) ∉ r) :
    ∃ a : Outcome, Called cs asked r j f [] a r ∧ nextPtr (data a.exit).length ≥ 2^64 := by
  let reply : EVM.Bytes := List.replicate (2^64-1) 0
  have len : reply.length = 2^64-1 := List.length_replicate
  refine ⟨⟨j, .reverted reply, 0, []⟩, ?_, ?_⟩
  · apply Called.others (w := ⟨j,r⟩) foreign (.done _) rfl (Nat.zero_le _)
    change reply.length < 2^64
    rw [len]
    decide
  · change nextPtr reply.length ≥ 2^64
    rw [len]
    decide

end
