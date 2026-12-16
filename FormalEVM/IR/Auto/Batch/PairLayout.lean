import FormalEVM.IR.Auto.Batch.AddressReads

/-! Discovery of a two-address table getter in a mixed interface. Signature,
argument order, result type, return value and absence of calls all matter. -/
namespace FormalEVM.IR.Auto.Batch.PairLayout
open DSL.Fixed

def endpoint {σ : Type} (table : σ → Nat → Nat → Nat) (name : String) : Endpoint σ :=
  query name [.scalar .address, .scalar .address] .uint
    (fun a _ x y => show DSL.Fixed.Flow Nat from pure (table a x y))

open Lean Meta Elab Inference

elab "infer_pair_reads " ds:term " using " table:term : term => do
  let table ← Term.elabTerm table none
  let ty ← whnf (← inferType table)
  unless ty.isForall do throwError "expected a pair projection"
  let σ := ty.bindingDomain!
  let nat := mkConst ``Nat
  unless ← isDefEq ty (← mkArrow σ (← mkArrow nat (← mkArrow nat nat))) do
    throwError "expected a Nat[address, address] projection"
  let methods ← Term.elabTermEnsuringType ds (mkApp (mkConst ``List [.zero]) (mkApp (mkConst ``Endpoint) σ))
  Term.synthesizeSyntheticMVarsNoPostponing
  let methods ← elements (← instantiateMVars methods)
  let table ← instantiateMVars table
  let mut ids := #[]
  for d in methods, i in [:methods.size] do
    let d := d.consumeMData
    unless d.isAppOfArity ``query 5 do continue
    if ← isDefEq d (← mkAppM ``endpoint #[table, d.getAppArgs[1]!]) then
      ids := ids.push i
  return toExpr ids.toList

end FormalEVM.IR.Auto.Batch.PairLayout
