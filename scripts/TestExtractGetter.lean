import FormalEVM.ThreePool.Owner

namespace FormalEVM.ThreePool.TestGetter
open EVM IR IR.Auto DSL.ThreePool Batch.Timed.Calls World.Execution
set_option maxRecDepth 64000
set_option maxHeartbeats 1500000

def fee := Surface.scalarQuery "fee" .uint Pool.fee
def rate : GetterEstimate := ⟨"fee()",2128,2324⟩

theorem feeValid : GetterEstimate.Valid code fields fee rate := by
  verify_getter GetterGas.checked at 2

example : GetterEstimate.Scalar code fields 0xddca3f43 2324 Pool.fee :=
  feeValid.scalar 2 (by exact ⟨_,rfl⟩) (by decide +kernel)

-- A row with the same gas cap cannot stand in for the requested getter.
example : True := by
  fail_if_success
    have : GetterEstimate.Valid code fields fee rate := by
      verify_getter GetterGas.checked at 4
  fail_if_success
    have : GetterEstimate.Valid code fields fee Owner.estimate := by
      verify_getter GetterGas.checked at 2
  fail_if_success
    have : GetterEstimate.Valid code fields fee {rate with frame := 2323} := by
      verify_getter GetterGas.checked at 2
  fail_if_success
    have : GetterEstimate.Valid code fields
        (Surface.scalarQuery "owner" .address Pool.futureOwner) Owner.estimate := by
      verify_getter GetterGas.checked at 4
  trivial

-- Applying the certificate with the caller's frame supports arbitrary
-- budgets, including budgets below the execution threshold.
example (j : State) (f : World.Frame) (s : Pool)
    (img : j.ledger.code f.codeAt = code) (native : World.Calls.precompile f.codeAt = false)
    (hit : Region.sig (World.Pure.input f) = 0x8da5cb5b)
    (allow : Region.allowed 4 (World.Pure.input f))
    (free : ¬Gate.locked j f.owner) (rep : Surface.Represents fields s (project j f.owner)) :
    ∃ t, t.current = (project j f.owner).current ∧
      ∃ cost need, cost ≤ need ∧ need ≤ 2324 ∧ ∀ gas,
        run j {f with gas} = some (if gas < need then ⟨j,.exception,0,[]⟩
          else ⟨patch j f.owner t,.returned (write 32 s.owner),gas-cost,[]⟩) :=
  Owner.tariff j f s img native hit allow free rep

end FormalEVM.ThreePool.TestGetter
