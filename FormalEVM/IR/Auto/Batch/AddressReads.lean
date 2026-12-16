import FormalEVM.IR.Auto.Batch.AddressLayout

/-! Address getters use the ordinary bounded read trace on 160-bit
arguments. The endpoint for the symbolic row keeps the address ABI. -/
namespace FormalEVM.IR.Auto.Batch.AddressReads
open DSL.Fixed Surface

def endpoint {σ : Type} (r : FieldRead σ) : Endpoint σ :=
  if r.count = some (2^160) ∧ r.kind = .uint then
    query r.name [.scalar .address] .uint (fun a _ k => show Flow Nat from pure (r.get a k))
  else r.endpoint

open Lean Meta Elab Inference

/-- Compare full query endpoints. Slot numbers refer to the scalar prefix,
and the single address book starts immediately after it. -/
private def propose (state book : Expr) (slots : Array Expr) (d : Expr) : MetaM (Option Expr) := do
  let d := d.consumeMData
  unless d.isAppOfArity ``query 5 do return none
  let name := d.getAppArgs[1]!
  let inputs ← elements d.getAppArgs[2]!
  let kind := d.getAppArgs[3]!
  if !inputs.isEmpty then
    let row ← mkAppM ``array #[name, mkNatLit slots.size, mkNatLit (2^160), mkConst ``Atom.uint, book]
    if ← isDefEq d (← mkAppM ``endpoint #[row]) then return some row
    return none
  let mut chosen := none
  for word in slots, i in [:slots.size] do
    let get ← mkLambdaFVars #[state] word
    let row ← mkAppM ``scalar #[name, mkNatLit i, kind, get]
    if ← isDefEq d (← mkAppM ``endpoint #[row]) then
      if chosen.isSome then return none
      chosen := some row
  return chosen

private def infer (ds enc table : Term) (select : Bool) : Term.TermElabM Expr := do
  let encode ← Term.elabTerm enc none
  let ty ← whnf (← inferType encode)
  unless ty.isForall do throwError "expected a scalar storage encoder"
  let σ := ty.bindingDomain!
  let nat := mkConst ``Nat
  let book ← Term.elabTermEnsuringType table (← mkArrow σ (← mkArrow nat nat))
  let methods ← Term.elabTermEnsuringType ds (mkApp (mkConst ``List [.zero]) (mkApp (mkConst ``Endpoint) σ))
  Term.synthesizeSyntheticMVarsNoPostponing
  let methods ← elements (← instantiateMVars methods)
  let book ← instantiateMVars book
  withLocalDeclD `state σ fun state => do
    let slots ← elements (mkApp encode state)
    let mut rows := #[]
    let mut ids := #[]
    for d in methods, i in [:methods.size] do
      let some row ← propose state book slots d | do
        if select then continue
        throwError "expected an unambiguous scalar or address getter at index {i}, got {d}"
      if select then ids := ids.push i
      else rows := rows.push row
    if select then return toExpr ids.toList
    mkListLit (mkApp (mkConst ``FieldRead) σ) rows.toList

elab "infer_address_reads " ds:term " using " enc:term " with_book " table:term : term =>
  infer ds enc table false

elab "infer_address_read_rows " ds:term " using " enc:term " with_book " table:term : term =>
  infer ds enc table true

end FormalEVM.IR.Auto.Batch.AddressReads
