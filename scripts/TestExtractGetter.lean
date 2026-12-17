import FormalEVM.ThreePool.Owner

namespace FormalEVM.ThreePool.TestGetter
open EVM IR IR.Auto DSL.ThreePool Batch.Timed.Calls World.Execution
set_option maxRecDepth 64000
set_option maxHeartbeats 1500000

def fee := Surface.scalarQuery "fee" .uint Pool.fee
def rate : GetterEstimate := ⟨"fee()",2128,2324⟩

theorem feeValid : GetterEstimate.Valid code fields fee rate := by
  verify_getter GetterGas.checked

example : ∀ s st, Surface.Represents fields s st → s.owner < 2^160 := by
  fail_if_success verify_address_width feeValid
  verify_address_width Owner.valid

example : True := by
  fail_if_success
    have : ∀ s st, Surface.Represents fields s st → s.futureOwner < 2^160 := by
      verify_address_width Owner.valid
  trivial

example : GetterEstimate.Scalar code fields 0xddca3f43 2324 Pool.fee := by
  verify_scalar_getter feeValid

-- Reuse two genuine certificates in a smaller group with different order.
-- The read group index now differs from the layout index for both getters.
def reordered : {bs : List GetterEstimate // FrameProof.obligations
    (GetterEstimate.Valid code fields) [Owner.endpoint,fee] bs} :=
  ⟨[Owner.estimate,rate],Owner.valid,feeValid,True.intro⟩

example : GetterEstimate.Scalar code fields 0xddca3f43 2324 Pool.fee := by
  have h : GetterEstimate.Valid code fields fee rate := by verify_getter reordered
  verify_scalar_getter h

-- The explicit index is still available for clients that already track it.
example : GetterEstimate.Valid code fields fee rate := by verify_getter reordered at 1

def duplicate : {bs : List GetterEstimate // FrameProof.obligations
    (GetterEstimate.Valid code fields) [fee,fee] bs} :=
  ⟨[rate,rate],feeValid,feeValid,True.intro⟩

def indexedFee := Surface.array "fee" 55 3 .uint (fun (s : Pool) n => s.fee + n)
def flatFee := Surface.scalar "fee" 6 .uint Pool.fee
def conflict := Surface.scalar "fee" 7 .address Pool.owner

#guard GetterEstimate.methodIndex? [indexedFee.endpoint,fee] fee == some 1
#guard GetterEstimate.methodIndex? [fee,conflict.endpoint] fee == none
#guard GetterEstimate.layoutIndex? [flatFee,indexedFee] "fee" == some 0
#guard GetterEstimate.layoutIndex? [indexedFee] "fee" == none
#guard GetterEstimate.layoutIndex? [flatFee,conflict] "fee" == none

example (_valid : GetterEstimate.Valid code [flatFee,conflict] fee rate) : True := by
  fail_if_success
    have : GetterEstimate.Scalar code [flatFee,conflict] 0xddca3f43 2324 Pool.fee := by
      verify_scalar_getter _valid
  trivial

-- A row with the same gas cap cannot stand in for the requested getter.
example : True := by
  fail_if_success
    have : GetterEstimate.Valid code fields fee rate := by
      verify_getter GetterGas.checked at 4
  fail_if_success
    have : GetterEstimate.Valid code fields fee Owner.estimate := by
      verify_getter GetterGas.checked
  fail_if_success
    have : GetterEstimate.Valid code fields fee {rate with frame := 2323} := by
      verify_getter GetterGas.checked
  fail_if_success
    have : GetterEstimate.Valid code fields
        (Surface.scalarQuery "owner" .address Pool.futureOwner) Owner.estimate := by
      verify_getter GetterGas.checked
  fail_if_success
    have : GetterEstimate.Valid code fields
        (Surface.scalarQuery "owner" .uint Pool.owner) Owner.estimate := by
      verify_getter GetterGas.checked
  fail_if_success
    have : GetterEstimate.Valid code fields fee rate := by verify_getter duplicate
  fail_if_success
    have : GetterEstimate.Scalar code fields 0xddca3f43 2324 Pool.owner := by
      verify_scalar_getter Owner.valid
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
