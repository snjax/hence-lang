import FormalEVM.IR.Auto.Batch.JournalReplay
import FormalEVM.IR.Auto.Batch.TransactionReport

/-! Diagnostics only. Describe the actual calls from the same deployment and
    request terms as the delivery theorem. No result is an input to the replay. -/
namespace FormalEVM.IR.Auto.Batch.JournalReplay
open Lean World

def report (d : Option Deployment) (xs : List ServiceReplay.Request) : Json := Id.run do
  let some a := d | return .null
  let some (samples, _) := play a.entry xs | return .null
  return Json.mkObj [("deployGas", toJson (a.creates.map (·.used))),
    ("calls", toJson (samples.map fun q => ProjectReplay.summaryTx q.tx q.keep))]

end FormalEVM.IR.Auto.Batch.JournalReplay
