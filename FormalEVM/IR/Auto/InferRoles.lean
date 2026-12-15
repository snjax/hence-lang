import FormalEVM.IR.Auto.InferRemote
import FormalEVM.IR.Auto.InferSends

namespace FormalEVM.IR.Auto.Inference
open Lean Meta Elab DSL.Fixed

/-- Partition the candidate ABI by symbolic target field. Compare projections
on a fresh state, never the concrete addresses supplied to a constructor.
The resulting hints must still prove Routes, FixedPeers and Supplies. -/
elab "infer_role " field:term " from " addresses:term " with " signatures:term : term => do
  let get ← Term.elabTerm field none
  let ty ← whnf (← inferType get)
  unless ty.isForall do throwError "expected a field projection"
  let targets ← Term.elabTermEnsuringType addresses
    (← mkArrow ty.bindingDomain! (← mkAppM ``List #[mkConst ``Nat]))
  let headers ← Term.elabTermEnsuringType signatures (← mkAppM ``List #[mkConst ``Header])
  Term.synthesizeSyntheticMVarsNoPostponing
  withLocalDeclD `state ty.bindingDomain! fun state => do
    let addrs ← elements (mkApp (← instantiateMVars targets) state)
    let methods ← elements (← instantiateMVars headers)
    unless addrs.size == methods.size do throwError "request and target counts differ"
    let target := mkApp (← instantiateMVars get) state
    let mut selected := #[]
    for a in addrs, h in methods do
      if ← isDefEq a target then selected := selected.push h
    if selected.isEmpty then throwError "unused external role {field}"
    mkListLit (mkConst ``Header) selected.toList

end FormalEVM.IR.Auto.Inference
