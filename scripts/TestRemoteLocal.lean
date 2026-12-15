import FormalEVM.IR.Auto.Batch.ReadPlan

/-! Regression for local gas bounds inside and after ERC-20 reads. The
    programs are byte windows starting after dispatch or lock acquisition. -/
namespace TestRemoteLocal
open FormalEVM IR.Auto IR.Auto.Batch IR.Auto.Batch.Timed FrameProof

private def prepare (tail : Remote.Trace) : Remote.Trace :=
  .op (.next (.push 4 0x18160ddd)) (.op (.next .zero) (.word 0 (.msize
    (.op (.next .zero) (.op (.next (.push 1 4)) (.op (.next (.push 1 28))
    (.op (.next .zero) (.op (.next .load) tail))))))))

private def request (reject : UInt8) : EVM.Bytes :=
  [99,24,22,13,221,95,82,89,95,96,4,96,28,95,84,90,250,61,89,20,22,21,96,reject,87]

private def getter := TokenPeer.interface .totalSupply
private def view := prepare (.direct 28 true (.msize (.op (.next .zero) .reply)))
private def code := request 28 ++ [89,95,243,91,95,95,253]

example : view.check code (EVM.jumpdests code) 0 = true := by decide +kernel
example : view.localLimit = some 2123 := by decide +kernel
example : Calls.readEstimate [getter] view =
    some (2123 + Calls.queryBudget getter (.direct 0 true) 4) := by decide +kernel

private def store : Remote.Trace :=
  .op (.next .zero) (.mload (.op (.next .zero) (.op .store .done)))
private def storeBytes : EVM.Bytes := [95,81,95,85,95,95,93,0,91,95,95,253]
private def two := prepare (.direct 58 true (prepare (.direct 58 true store)))
private def pairCode := request 58 ++ request 58 ++ storeBytes

example : two.check pairCode (EVM.jumpdests pairCode) 0 = true := by decide +kernel
example : store.localLimit = some 22110 := by decide +kernel
example : Calls.readEstimate [getter,getter] two = some (2123 +
    Calls.queryBudget getter (.direct 0 true) (2123 +
      Calls.queryBudget getter (.direct 0 true) (22110 + 104))) := by decide +kernel

-- A quoted price alone is never a certificate for a mutated image.
private def changed := request 58 ++ request 57 ++ storeBytes
example : two.check changed (EVM.jumpdests changed) 0 = false := by decide +kernel
example : Calls.readEstimate [getter] two = none := by decide +kernel
example : Calls.readEstimate [getter,getter] view = none := by decide +kernel
example : Calls.readEstimate [TokenPeer.interface .transfer] view = none := by decide +kernel

-- Even if a model knows the runtime value, this numerical pass does
-- not assign an unproved universal bound to a dynamic memory offset.
example : (Remote.Trace.mload .done).localLimit = none := by decide +kernel
example : Calls.readEstimate [] (.mstore .reply) = none := by decide +kernel
example : Calls.readEstimate [] (.branch 1 .done .reply) = none := by decide +kernel
example : (Remote.Trace.branch 1 store .reply).localLimit = some (10 + 22110) := by decide +kernel

end TestRemoteLocal
