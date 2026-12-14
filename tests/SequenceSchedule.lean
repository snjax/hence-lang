import FormalEVM.IR.Auto.Remote.Sequence.Staged

namespace FormalEVM.IR.Auto.FrameProof.Remote.Sequence
open DSL.Fixed

example {α : Type} {P : Prop} (k : Nat → DSL.Fixed.Flow α → Prop) (x y z : Nat)
    (resume : Nat → Nat → Nat → DSL.Fixed.Flow α)
    (h : edge P (DSL.Checked.Bin.eval .sub x y) k
      (DSL.Fixed.Flow.bind (liftM (DSL.Checked.sub x y)) fun r =>
       DSL.Fixed.Flow.bind (liftM (DSL.Checked.mul x z)) fun p =>
       DSL.Fixed.Flow.bind (liftM (DSL.Checked.add p y)) fun q => resume p q r)) :
    edge P (DSL.Checked.Bin.eval .sub x y) k
      (DSL.Fixed.Flow.bind (liftM (DSL.Checked.mul x z)) fun p =>
       DSL.Fixed.Flow.bind (liftM (DSL.Checked.add p y)) fun q =>
       DSL.Fixed.Flow.bind (liftM (DSL.Checked.sub x y)) fun r => resume p q r) := by
  schedule_edge
  exact h

-- The chosen computation uses a previously bound word.
example {α : Type} {P : Prop} (k : Nat → DSL.Fixed.Flow α → Prop) (x y z : Nat)
    (resume : Nat → Nat → DSL.Fixed.Flow α) :
    let goal := edge P (DSL.Checked.Bin.eval .sub x y) k
      (DSL.Fixed.Flow.bind (liftM (DSL.Checked.mul x z)) fun p =>
       DSL.Fixed.Flow.bind (liftM (DSL.Checked.sub p y)) fun r => resume p r)
    goal → goal := by
  intro goal h
  unfold goal at *
  fail_if_success schedule_edge
  exact h

-- A failed call or distinct revert reason cannot be discarded.
example {α : Type} {P : Prop} (k : Nat → DSL.Fixed.Flow α → Prop) (x y : Nat)
    (op : DSL.Fixed.Flow Nat) (resume : Nat → Nat → DSL.Fixed.Flow α) :
    let goal := edge P (DSL.Checked.Bin.eval .sub x y) k
      (DSL.Fixed.Flow.bind op fun p =>
       DSL.Fixed.Flow.bind (liftM (DSL.Checked.sub x y)) fun r => resume p r)
    goal → goal := by
  intro goal h
  unfold goal at *
  fail_if_success schedule_edge
  exact h

-- A successful alignment must still account for all three overflow checks.
example (x y z : Nat) :
    edge True (DSL.Checked.Bin.eval .sub x y) (fun r =>
      edge True (DSL.Checked.Bin.eval .mul z x) (fun p =>
        edge True (DSL.Checked.Bin.eval .add p y) (fun q rest =>
          rest = .done (p,q,r))))
      (DSL.Fixed.Flow.bind (liftM (DSL.Checked.mul x z)) fun p =>
       DSL.Fixed.Flow.bind (liftM (DSL.Checked.add p y)) fun q =>
       DSL.Fixed.Flow.bind (liftM (DSL.Checked.sub x y)) fun r => .done (p,q,r)) := by
  sequence_align

-- Machine code has folded the scale and reduced an input to a word.
-- Scheduling still requires a proof that the reduction was exact.
example (x y z : Nat) (hz : z < 2^256) :
    edge True (DSL.Checked.Bin.eval .mul 1000000000000000000000000000000 (z % 2^256)) (fun p =>
      edge True (DSL.Checked.Bin.eval .div x y) (fun r rest => rest = .done (r,p)))
      (DSL.Fixed.Flow.bind (liftM (DSL.Checked.div x y)) fun r =>
       DSL.Fixed.Flow.bind (liftM (DSL.Checked.mul z (10^12 * 10^18))) fun p =>
       .done (r,p)) := by
  sequence_schedule [hz]
  rfl

example (x y z : Nat) :
    let goal := edge True (DSL.Checked.Bin.eval .mul 1000000000000000000000000000001 z) (fun p =>
      edge True (DSL.Checked.Bin.eval .div x y) (fun r rest => rest = .done (r,p)))
      (DSL.Fixed.Flow.bind (liftM (DSL.Checked.div x y)) fun r =>
       DSL.Fixed.Flow.bind (liftM (DSL.Checked.mul z (10^12 * 10^18))) fun p =>
       .done (r,p))
    goal → goal := by
  intro goal h
  unfold goal at *
  fail_if_success schedule_edge
  exact h

end FormalEVM.IR.Auto.FrameProof.Remote.Sequence
