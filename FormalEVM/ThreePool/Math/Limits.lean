import FormalEVM.IR.Checked.Limit
import FormalEVM.ThreePool.Math.Auto
import FormalEVM.ThreePool.Math.Ramp

/-! Gas certificates are inferred from the solver schedule, including its
relocated jumps. The bound is independent of the argument values. -/
namespace FormalEVM.ThreePool.Math
open IR.Checked

def Auto.billLimit (u : Loop.Update) (reject entry k : Nat) :
    {n : Nat // ∀ p v, bill u reject entry p k v ≤ n} :=
  inferLimit (n := max (Loop.limit reject entry 1 u.plan 5 k)
    (Loop.limit reject entry 1 u.plan 3 k)) (by
    intro p v
    cases p with
    | inv => exact Nat.le_trans (Loop.gas_le ..) (Nat.le_max_left ..)
    | out => exact Nat.le_trans (Loop.gas_le ..) (Nat.le_max_right ..))

def limitD (u : Loop.Update) (pc start reject : Nat) :
    {n : Nat // ∀ b a, gasD pc start reject b a (Auto.bill u) ≤ n} :=
  inferLimit (by
    intro b a
    unfold gasD initGas
    bound_gas ((Auto.billLimit u _ _ _).property _ _))

def limitY (u : Loop.Update) (pc reject : Nat) :
    {n : Nat // ∀ x z a d, gasY pc reject x z a d (Auto.bill u) ≤ n} :=
  inferLimit (by
    intro x z a d
    unfold gasY
    bound_gas ((Auto.billLimit u _ _ _).property _ _))

/-- The caller already handles the expired case. The remaining subroutine
    starts at the live branch, so its limit excludes the entry comparison. -/
def limitRampActive (up reject : Nat) :
    {n : Nat // ∀ a b s u t, Ramp.liveGas up reject a b s u t ≤ n} :=
  inferLimit (by
    intro a b s u t
    unfold Ramp.liveGas
    bound_gas (Nat.le_refl _))

def limitRamp (live up reject : Nat) :
    {n : Nat // ∀ a b s u t, gasRamp live up reject a b s u t ≤ n} :=
  inferLimit (by
    intro a b s u t
    unfold gasRamp Ramp.liveGas
    bound_gas (Nat.le_refl _))

end FormalEVM.ThreePool.Math
