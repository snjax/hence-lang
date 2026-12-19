import Hence.DSL.Fixed.Balances
import Hence.DSL.Fixed.Declarations
import Hence.IR.Auto.Batch.AccountHistory

namespace Hence.IR.Auto.Batch.Accounts
open Lean Meta Elab

/-- Infer all projections by type and reject any extra storage. -/
elab "account_columns " σ:ident : term => do
  let type ← Term.elabType σ
  let some name := type.constName? | throwError "expected an account record"
  let env ← getEnv
  unless isStructure env name do throwError "expected an account structure"
  let fields := getStructureFields env name
  unless fields.size == 2 || fields.size == 3 do
    throwError "expected one UInt, one UInt[address] and optionally one UInt[address, address] field"
  withLocalDeclD `s type fun s => do
    let mut total := none
    let mut balances := none
    let mut limits := none
    let n := mkConst ``Nat
    for field in fields do
      let some proj := getProjFnForField? env name field | throwError "missing projection {field}"
      let value ← mkAppM proj #[s]
      let t ← inferType value
      if ← isDefEq t (mkConst ``Nat) then
        if total.isSome then throwError "duplicate UInt field"
        total := some (mkConst proj)
      else if ← isDefEq t (← mkArrow (mkConst ``Nat) (mkConst ``Nat)) then
        if balances.isSome then throwError "duplicate UInt[address] field"
        balances := some (mkConst proj)
      else if ← isDefEq t (← mkArrow n (← mkArrow n n)) then
        if limits.isSome then throwError "duplicate UInt[address, address] field"
        limits := some (mkConst proj)
      else throwError "expected UInt, UInt[address] or UInt[address, address] at {field}"
    let some x := total | throwError "missing UInt supply"
    let some y := balances | throwError "missing UInt[address] field"
    let z ← match limits with
      | some proj => pure proj
      | none => mkLambdaFVars #[s] (mkLambda `a .default n (mkLambda `b .default n (mkNatLit 0)))
    mkAppM ``Columns.mk #[x, y, ← mkListLit (mkConst ``DSL.Fixed.Event) [], z]

/-- A source invariant must follow from the actual conserved columns.
A stronger user condition must never be silently skipped by the compiler. -/
def Checked {σ : Type} (cols : Columns σ) (init code : EVM.Bytes) (ctor : DSL.Fixed.Constructor σ)
    (ds : List (DSL.Fixed.Endpoint σ)) (condition : σ → Prop) :=
  Conserved cols init code ctor ds ∧ Histories cols init ctor ∧
  ∀ s, Issued cols s → condition s

end Hence.IR.Auto.Batch.Accounts
