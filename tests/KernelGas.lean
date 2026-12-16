import FormalEVM.ThreePool.VirtualHints
import FormalEVM.IR.Auto.Remote.Sequence.LocalBound

/-! Actual lifted solver calls and the two trace interpreters. The prices
are regression expectations. No price is an input to the verifier. -/
namespace TestKernelGas
open FormalEVM IR.Checked IR.Auto.FrameProof ThreePool
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

example : amplifier.limit = some 189 ∧ invariantD.limit = some 174624 ∧
    solveY.limit = some 84546 := by decide +kernel
example : virtualBody.localLimit = some 191922 := by decide +kernel

-- Every kernel can also exit at the rejection boundary.
example : (virtualBody.frontier.map fun t => match t with
    | .revert => 0 | .invoke _ ret _ => ret | _ => 1) =
    [0,0,0,0,0,2373] := by decide +kernel

private def two : Remote.Sequence.Trace :=
  .kernel invariantD 0 (.kernel solveY 0 .done)
example : two.localLimit = some (174624 + 84546) ∧ two.frontier.length = 3 :=
  by decide +kernel

-- Forget only the cost proof, retaining the same linked method certificate.
private def erase (k : Kernel) : Kernel :=
  { k with
    limit := none
    certified := by
      intro i m tail ret args dst room arity words ok
      obtain ⟨paid,_,path⟩ := k.certified (i := i) (m := m) dst room arity words ok
      exact ⟨paid,KernelBudget.unknown,path⟩ }

example : (Remote.Trace.kernel (erase amplifier) 0 .reply).localLimit = none ∧
    (Remote.Sequence.Trace.kernel (erase solveY) 0 .done).localLimit = none :=
  by decide +kernel

-- A literal seen before a call does not describe the returned word.
example : (Remote.Trace.op (.next .zero) (.kernel amplifier 0 (.mload .reply))).localLimit =
    none := by decide +kernel

-- Change the validated arithmetic schedule independently of ThreePool.
private def price (ops : List Op) (reject : Nat) :
    {n : Nat // ∀ xs out, 7 + finishGas reject ops xs out ≤ n} :=
  inferLimit (by intro xs out; bound_gas (Nat.le_refl _))

example : (price [.bin .add,.bin .sub] 1).val = 7+28+34+11 ∧
    (price [.bin .div] 1).val = 7+30+11 := by decide +kernel
end TestKernelGas
