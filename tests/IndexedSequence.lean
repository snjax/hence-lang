import FormalEVM.IR.Auto.Remote.Sequence.Indexed

open FormalEVM FormalEVM.IR.Auto.FrameProof.Remote
open FormalEVM.IR.Auto.FrameProof.Remote.Sequence

example : ∀ i j, distinct 3 i j → i + j ≤ 3 := by
  split_pairs
  all_goals decide +kernel

example : ∀ i j, distinct 5 i j → i + j ≤ 7 := by
  split_pairs
  all_goals decide +kernel

-- Nested checked scales used to exhaust memory during kernel conversion.
example (x y : Nat) (k : Nat × Nat → DSL.Fixed.Flow Nat)
    (P : DSL.Fixed.Flow Nat → Prop) (h : ∀ v, P v) :
    P (DSL.Fixed.Flow.bind (liftM ((DSL.Checked.mul x (10^18)).bind fun g =>
      (DSL.Checked.mul y (10^18)).bind fun a => some (g / (10^18),a / (10^18)))) k) := by
  generalize e : DSL.Fixed.Flow.bind _ _ = program
  simp only [scalePow] at e
  sequence_binds e
  subst program
  exact h _

namespace FormalEVM.IR.Auto.FrameProof.Remote.Sequence
open EVM DSL.Fixed
variable {σ : Type} {data : Nat → Nat} {i : EVM.Input} {e : Storage.Env}
    {clock : Nat} {logs : List Storage.Log} {Q : Postcondition σ} {tail : Trace}
    {ws xs : List Nat} {t : Storage.State} {prog : DSL.Fixed.Flow (Result σ)}


example {x y : Nat} (hx : x < 2^256) (hy : y < 2^256) :
    Trace.eval data i e clock logs Q
      (.op (.dup 2) (.op (.dup 2) (.op (.next (.binary .gt)) (.op (.next (.push 2 6446))
      (.branch 6446
        (.op (.swap 1) (.op (.next .label) (.op (.next (.binary .sub)) tail)))
        (.op (.next .label) (.op (.next (.binary .sub)) tail)))))))
      [x,y] t ws prog =
        tail.eval data i e clock logs Q [max x y - min x y] t ws prog := by
  sequence_machine [hx,hy,reducedDifference]
-- A different successor cannot be discarded, even with the same stack.
example {x y d : Nat} (other : Trace) :
    Trace.eval data i e clock logs Q
      (.op (.dup 2) (.op (.dup 2) (.op (.next (.binary .gt)) (.op (.next (.push 2 d))
      (.branch d
        (.op (.swap 1) (.op (.next .label) (.op (.next (.binary .sub)) other)))
        (.op (.next .label) (.op (.next (.binary .sub)) tail)))))))
      [x,y] t ws prog →
      0 = 0 := by
  fail_if_success rw [absBlock]
  intro
  rfl

end FormalEVM.IR.Auto.FrameProof.Remote.Sequence
