import FormalEVM.IR.Auto.Batch.ProjectInputs
import FormalEVM.IR.Auto.Batch.ProjectReceipts
import FormalEVM.IR.Auto.Batch.TransactionReport

/-! Materialise one Fixed network from decisions about deployment and calls,
    never from expected replies. The resulting trace is an input to the same
    independent network, role, DSL and gas checks as a supplied trace.
    ProjectReplay's zero-value, empty access-list envelope applies throughout. -/
namespace FormalEVM.IR.Auto.Batch.ProjectReplay
open World World.Execution

inductive Action where
  | create (deployment : CreateInput)
  | call (sender target : Address) (input : Bytes) (limit : Nat) (now : Fin EVM.modulus)

def execute (images : Images) (xs : List Action) : Option (List Transaction) := do
  let mut j : State := {ledger := {state := {}}}
  let mut receipts := []
  for x in xs do
    match x with
    | .create d =>
      let t ← d.receipt images
      j ← (checkTx images j t).toOption
      receipts := t :: receipts
    | .call sender target input limit now =>
      if Calls.precompile target || j.ledger.code sender != [] || j.ledger.code target == [] then
        failure
      let t : Transaction := ⟨none,sender,target,input,limit,0,now,.refused,[],[]⟩
      let q := ProjectNetwork.input t
      if q.limit != limit then failure
      let o ← World.Execution.run (q.credit j) q.frame
      j := q.settle j o
      receipts := {t with
        result := o.exit, used := q.used o j
        logs := j.ledger.state.logs, children := o.observed.map child} :: receipts
  return receipts.reverse

def executionReport (ts : List Transaction) : Lean.Json :=
  Lean.toJson (ts.map fun t => summaryTx t true)

end FormalEVM.IR.Auto.Batch.ProjectReplay
