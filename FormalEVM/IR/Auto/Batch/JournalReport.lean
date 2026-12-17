import FormalEVM.IR.Auto.Batch.JournalPartition
import FormalEVM.IR.Auto.Batch.TransactionReport

/-! Diagnostics only. Project labels and receipt data from one execution of
    the deployment and requests in the statement. The proof checks its own
    execution independently and never uses any of these numbers as input. -/
namespace FormalEVM.IR.Auto.Batch.JournalReplay
open Lean World

def reportSamples (a : Deployment) (samples : List Sample) : Json :=
  Json.mkObj [("deployGas", toJson (a.creates.map (·.used))),
    ("receipts", toJson (samples.map fun q => ProjectReplay.receiptTx q.tx)),
    ("calls", toJson (samples.map fun q => ProjectReplay.summaryTx q.tx q.keep))]

def report (d : Option Deployment) (xs : List ServiceReplay.Request) : Json := Id.run do
  let some a := d | return .null
  let some (samples, _) := play a.entry xs | return .null
  return reportSamples a samples

def labels (a : Deployment) (samples : List Sample) (token : Address)
    (catalog : Catalogs) (p : DSL.Bounded.Program) (writer : Nat) : Option (List Nat) := do
  let qs := samples.map Sample.record
  let keys := Leaf.Ledger.collect token (visits qs)
  if h : Leaf.Ledger.separated keys = true then
    let (total,malformed) ← partitionOf (catalog ⟨keys,h⟩) token p writer qs
    let selected := samples.filter fun q => q.frame.owner == token && q.frame.value == 0 && EVM.read 4 q.frame.data == writer
    let absent := selected.countP (noCodeQuery a.client.target)
    let rejected := selected.countP fun q =>
      q.receipt.children.isEmpty && q.receipt.result.exit == .reverted []
    let exhausted := selected.countP fun q =>
      q.receipt.children.isEmpty && q.receipt.result.exit == .exception
    let afterQuery := selected.countP fun q =>
      !q.receipt.children.isEmpty && q.receipt.result.exit == .exception
    let inQuery := selected.countP fun q =>
      q.receipt.result.observed.any (·.exit == .exception)
    let denied := selected.filter (deniedQuery a.client.target)
    let self := denied.countP fun q =>
      q.receipt.result.observed.any (·.frame.owner == token)
    return [total,malformed,absent,rejected,exhausted,afterQuery,inQuery,denied.length,self]
  else none

end FormalEVM.IR.Auto.Batch.JournalReplay
