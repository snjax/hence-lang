import FormalEVM.IR.Auto.Batch.ValueReplay
import FormalEVM.IR.Auto.ServiceJournal

/-! Build transaction-funded service inputs from the call suffix of a value
    replay. Creation is a separate installation step. The adapter never reads
    claimed outputs, fees used, balances or child calls to drive execution.
    Receipt comparisons and roster checks remain in ValueReplay.checkTx. -/
namespace FormalEVM.IR.Auto.Batch.FundedInputs
open World World.Execution ServiceReplay

def request (t : ValueReplay.Transaction) : Option Request := do
  let intrinsic := Request.intrinsic t.input
  if t.deploy.isSome || Calls.precompile t.target || Calls.precompile t.sender ||
      t.limit < intrinsic || t.limit ≥ 2^64 || t.price ≥ EVM.modulus then none
  else
    let entry : Opening := {
      timestamp := t.now
      warm := fun a => a == t.sender || a == t.target || Calls.precompile a }
    pure {frame := ⟨t.target,t.target,t.sender,t.value,t.input,t.limit - intrinsic,false⟩,
          opening := some entry, fee := some t.price}

def requests (txs : List ValueReplay.Transaction) : Option (List Request) := txs.mapM request

end FormalEVM.IR.Auto.Batch.FundedInputs
