import FormalEVM.Proof.Ledger.History
import FormalEVM.DSL.Ledger.Series

open FormalEVM EVM IR.Trace Proof.Ledger DSL.Ledger

#print axioms Journal.explains
#print axioms Journal.Series.fromGenesis
#print axioms history
#print axioms Package.accounting
#print axioms Package.observed

/- Pin the public accounting result without assuming that allowance keys are disjoint. -/
example {raw d initcode rt} (cert : Package raw d initcode rt)
    {sender addr gas : Nat} {access : Deployment.AccessList}
    (senderFit : sender < 2^160)
    (paid : Deployment.base initcode + Deployment.accessFee access + cost d rt sender addr access +
      Deployment.deposit rt ≤ gas)
    (qs : List Request) (env : ∀ q ∈ qs, q.env.self = addr ∧ q.env.caller < 2^160) :
    let st := post d sender addr access
    let last := qs.foldl (applyCall rt) st
    let log := entries rt st qs
    last.current 1 = d.amount ∧
    ∀ a, a < 2^160 → last.current (LP.units a) + (log.map (Journal.sentBy a)).sum =
      (if sender = a then d.amount else 0) + (log.map (Journal.receivedBy a)).sum :=
  (cert.observed.history sender addr gas access senderFit paid qs env).2.2
