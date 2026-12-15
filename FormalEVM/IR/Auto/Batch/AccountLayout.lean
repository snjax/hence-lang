import FormalEVM.DSL.Fixed.Balances
import FormalEVM.DSL.Fixed.Declarations
import FormalEVM.IR.Auto.Batch.AccountHistory

namespace FormalEVM.IR.Auto.Batch.Accounts
open Lean Meta Elab

/-- Infer both projections by type and reject any extra storage. -/
elab "account_columns " σ:ident : term => do
  let type ← Term.elabType σ
  let some name := type.constName? | throwError "expected an account record"
  let env ← getEnv
  unless isStructure env name do throwError "expected an account structure"
  let fields := getStructureFields env name
  unless fields.size == 2 do throwError "expected exactly one Nat and one Nat[address] field"
  withLocalDeclD `s type fun s => do
    let mut total := none
    let mut balances := none
    for field in fields do
      let some proj := getProjFnForField? env name field | throwError "missing projection {field}"
      let value ← mkAppM proj #[s]
      let t ← inferType value
      if ← isDefEq t (mkConst ``Nat) then
        total := some (mkConst proj)
      else if ← isDefEq t (← mkArrow (mkConst ``Nat) (mkConst ``Nat)) then
        balances := some (mkConst proj)
      else throwError "expected Nat or Nat[address] at {field}"
    let some x := total | throwError "missing Nat supply"
    let some y := balances | throwError "missing Nat[address] field"
    mkAppM ``Columns.mk #[x, y, ← mkListLit (mkConst ``DSL.Fixed.Event) []]

/-- A source invariant must follow from the actual conserved columns.
A stronger user condition must never be silently skipped by the compiler. -/
def Checked {σ : Type} (cols : Columns σ) (init code : EVM.Bytes) (ctor : DSL.Fixed.Constructor σ)
    (ds : List (DSL.Fixed.Endpoint σ)) (condition : σ → Prop) :=
  Conserved cols init code ctor ds ∧ Histories cols init ctor ∧
  ∀ s, Issued cols s → condition s

end FormalEVM.IR.Auto.Batch.Accounts
