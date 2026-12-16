import FormalEVM.DSL.Fixed.CheckedMax
import FormalEVM.DSL.Fixed.Protocol
import FormalEVM.EVM.Machine

namespace FormalEVM.IR.Auto.FrameProof.Remote.Sequence
open EVM DSL.Fixed

private theorem lifted (n : Nat) : (liftM (some n) : Flow Nat) = .done n := rfl

/-- Collapse the checked quotient and its correction in a Flow, with an
arbitrary continuation. This rewrites the model during replay. All machine
instructions, including the DIV guard and word reductions, are still lifted. -/
def rounded {α : Type} (n d : Nat) (k : Nat → Flow α) : Flow α :=
    (Flow.bind (liftM (DSL.Checked.div n d)) fun q =>
      Flow.bind (liftM (DSL.Checked.mul q d)) fun p =>
      Flow.bind (liftM (DSL.Checked.sub n p)) fun r =>
      Flow.bind (liftM (DSL.Checked.add r 1)) fun a =>
      Flow.bind (liftM (DSL.Checked.div 1 a)) fun b =>
      Flow.bind (liftM (DSL.Checked.sub 1 b)) fun c =>
      Flow.bind (liftM (DSL.Checked.add q c)) k)

theorem foldRoundUp {α : Type} (n d : Nat) (k : Nat → Flow α) :
    (Flow.bind (liftM (DSL.Checked.div n d)) fun q =>
      Flow.bind (liftM (DSL.Checked.mul q d)) fun p =>
      Flow.bind (liftM (DSL.Checked.sub n p)) fun r =>
      Flow.bind (liftM (DSL.Checked.add r 1)) fun a =>
      Flow.bind (liftM (DSL.Checked.div 1 a)) fun b =>
      Flow.bind (liftM (DSL.Checked.sub 1 b)) fun c =>
      Flow.bind (liftM (DSL.Checked.add q c)) k) = rounded n d k := rfl

theorem roundUpFlow {α : Type} {n d : Nat} (k : Nat → Flow α)
    (hn : n < 2^256) (hd : d < 2^256) :
    rounded n d k =
    if d = 0 then .fail else k ((flag (d * (n / d) % 2^256 < n) + n / d) % 2^256) := by
  unfold rounded
  by_cases z : d = 0
  · subst d; rfl
  have pos := Nat.pos_of_ne_zero z
  have prod := Nat.div_mul_le_self n d
  have small := Nat.mod_lt n pos
  have size : n % d + 1 < 2^256 := Nat.lt_of_le_of_lt small hd
  simp only [DSL.Checked.div, ite_eq_right z, DSL.Checked.mul, ite_eq_left (Nat.lt_of_le_of_lt prod hn),
    Flow.bind, lifted, DSL.Checked.sub, ite_eq_left prod, ← Nat.mod_eq_sub_div_mul,
    DSL.Checked.add, ite_eq_left size, ite_eq_right (Nat.succ_ne_zero _)]
  by_cases exactDiv : n % d = 0
  · have eq := Nat.mod_add_div n d
    rw [exactDiv, Nat.zero_add] at eq
    have fit := Nat.lt_of_le_of_lt (Nat.div_le_self n d) hn
    simp [-Nat.reducePow,Flow.bind, lifted, exactDiv, flag, eq, Nat.mod_eq_of_lt hn, fit,Nat.mod_eq_of_lt fit]
  · have rpos := Nat.pos_of_ne_zero exactDiv
    have less := Nat.div_lt_self (Nat.lt_of_lt_of_le rpos (Nat.mod_le ..))
      (Nat.lt_of_le_of_lt rpos small)
    have lt : d * (n / d) < n := by have := Nat.mod_add_div n d; omega
    have fit := Nat.lt_of_le_of_lt less hn
    simp [-Nat.reducePow,Flow.bind, lifted,Nat.div_eq_of_lt (show 1 < n % d + 1 from Nat.succ_lt_succ rpos),
      flag, Nat.mod_eq_of_lt (Nat.lt_trans lt hn), lt, Nat.add_comm 1 (n / d), fit, Nat.mod_eq_of_lt fit]

end FormalEVM.IR.Auto.FrameProof.Remote.Sequence
