import FormalEVM.IR.Auto.Batch.ValueReplay
import FormalEVM.IR.Auto.ServiceJournal

/-! Build transaction-funded service inputs from the call suffix of a value
    replay. Creation is a separate installation step. The adapter never reads
    claimed outputs, fees used, balances or child calls to drive execution.
    Receipt comparisons and roster checks remain in ValueReplay.checkTx. -/
namespace FormalEVM.IR.Auto.Batch.FundedInputs
open World World.Execution ServiceReplay

def request (t : ValueReplay.Transaction) : Option Request := do
  guard t.deploy.isNone
  Request.funded t.sender t.target t.value t.input t.limit t.price t.now t.access

def requests (txs : List ValueReplay.Transaction) : Option (List Request) := txs.mapM request

end FormalEVM.IR.Auto.Batch.FundedInputs
