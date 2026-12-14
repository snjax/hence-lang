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
