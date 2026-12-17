import FormalEVM.IR.Auto.Batch.ProjectInputs
import FormalEVM.IR.Auto.Batch.ProjectReceipts
import FormalEVM.IR.Auto.Batch.TransactionReport

/-! Materialise one Fixed network from decisions about deployment and calls,
    never from expected replies. The resulting trace is an input to the same
    independent network, role, DSL and gas checks as a supplied trace.
    This input format uses zero value and transaction-level access lists. -/
namespace FormalEVM.IR.Auto.Batch.ProjectReplay
open World World.Execution

inductive Action where
  | create (deployment : CreateInput)
  | call (sender target : Address) (input : Bytes) (limit : Nat) (now : Fin EVM.modulus)
      (access : EVM.Deployment.AccessList)

def execute (images : Images) (xs : List Action) : Option (List Transaction) := do
  let mut j : State := {ledger := {state := {}}}
  let mut receipts := []
  for x in xs do
    match x with
    | .create d =>
      let t ← d.receipt images
      j ← (checkTx images j t).toOption
      receipts := t :: receipts
    | .call sender target input limit now access =>
      if !Access.valid access || Calls.precompile target || j.ledger.code sender != [] || j.ledger.code target == [] then
        failure
      let t : Transaction := ⟨none,sender,target,input,limit,0,now,.refused,[],[],access,[]⟩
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

/-- The same request projection and certified readers/writers as in the scope
    theorem. Keep roles sharing one runtime distinguishable in the report. -/
def scopeReport {σ : Type} (ds : List (DSL.Fixed.Endpoint σ)) (r w : List Nat)
    (ts : List Transaction) (index : Nat) : Lean.Json :=
  Lean.toJson ((deployments ts index).map fun x =>
    let qs := requestsFor ts [x]
    let keys := PairScope.collect ds r w (qs.map PairScope.probe)
    Lean.Json.mkObj [("target", Lean.toJson x.val), ("requests", Lean.toJson qs.length),
      ("allowances", Lean.toJson keys.eraseDups)])

end FormalEVM.IR.Auto.Batch.ProjectReplay
