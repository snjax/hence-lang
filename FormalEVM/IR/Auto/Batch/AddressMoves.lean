import FormalEVM.IR.Auto.Batch.AddressLayout
import FormalEVM.IR.Auto.InferUpdates
import FormalEVM.DSL.Fixed.Transfer

/-! Untrusted discovery of local moves in a mixed Fixed API. A move has
its own method index and emitter. The empty scalar write list does not
represent the two ordered writes to the address book. Replay still checks
the full storage projection against the original endpoint. -/
namespace FormalEVM.IR.Auto.Batch.AddressMoves
open DSL.Fixed Lean Meta Elab Inference

/-- Compare every field on the same fresh symbols, including the complete
book returned by transferUnits. No enumeration of its domain is needed. -/
private def checkState (state post book moved : Expr) : MetaM Unit := do
  let some name := (← inferType state).constName? | throwError "expected a state record"
  let env ← getEnv
  unless isStructure env name do throwError "expected a state record"
  let mut found := false
  for field in getStructureFields env name do
    let some proj := getProjFnForField? env name field | throwError "missing projection {field}"
    let before ← mkAppM proj #[state]
    let after ← mkAppM proj #[post]
    let nat := mkConst ``Nat
    let ty ← inferType before
    if (← isDefEq ty nat) || (← isDefEq ty (← mkArrow nat (← mkArrow nat nat))) then
      unless ← isDefEq before after do throwError "move changes unrelated field {field}"
    else
      unless !found && (← isDefEq before (mkApp book state)) && (← isDefEq after moved) do
        throwError "expected the updated address book at {field}"
      found := true
  unless found do throwError "missing address book"

private def propose (state ctx book : Expr) (events : Array Expr) (d : Expr) : MetaM Expr := do
  let d := d.consumeMData
  -- ackAction adds [1] on success outside the transition. Keep its original
  -- header so the backend and replay can distinguish both return conventions.
  unless d.isAppOfArity ``action 4 || d.isAppOfArity ``ackAction 4 do
    throwError "expected a local action with no output or a bool acknowledgement"
  let signature ← mkListLit (mkConst ``Field)
    [mkApp (mkConst ``Field.scalar) (mkConst ``Atom.address),
     mkApp (mkConst ``Field.scalar) (mkConst ``Atom.uint)]
  unless ← isDefEq d.appFn!.appArg! signature do throwError "expected (address, uint256)"
  let nat := mkConst ``Nat
  withLocalDeclD `dst nat fun dst => withLocalDeclD `amount nat fun amount => do
    let call := mkAppN d.appArg! #[state,ctx,dst,amount]
    let sender := mkApp (mkConst ``Context.sender) ctx
    let funds := mkApp book state
    Update.withTemps ctx #[dst,amount] #[mkApp funds sender,mkApp funds dst] #[] call
      (fun temps tests body => do
        unless temps.isEmpty do throwError "unexpected intermediate calculation before a move"
        unless body.isAppOf ``Bind.bind do throwError "expected a checked move"
        let step := body.appFn!.appArg!.consumeMData
        let expected := mkApp4 (mkConst ``transferUnits) (mkApp book state) sender dst amount
        unless step.isAppOf ``liftM && step.appArg!.consumeMData.isAppOfArity ``transferUnits 4 &&
            (← isDefEq step.appArg! expected) do
          throwError "expected transferUnits on the address book with msg.sender, destination and amount"
        withLocalDeclD `moved (← mkArrow nat nat) fun moved => do
          let result ← whnf (mkApp body.appArg! moved)
          unless result.isAppOf ``Flow.done do throwError "expected a direct result after the move"
          let r := result.appArg!
          unless (← elements (← mkAppM ``Result.values #[r])).isEmpty do
            throwError "unexpected return values after the move"
          checkState state (← mkAppM ``Result.state #[r]) book moved
          let logs ← Update.emissions ctx #[dst,amount] r
          for log in (← elements logs) do
            let event ← mkAppM ``Update.Emission.event #[log]
            unless ← events.anyM (isDefEq event) do throwError "undeclared event in move"
          mkAppM ``Update.Plan.mk #[← mkAppM ``Endpoint.header #[d],
            toExpr tests.toList, toExpr ([] : List (Nat × Update.Source)), logs])
      (fun op => pure (op.consumeMData.isAppOfArity ``transferUnits 4))

private def infer (ds table es : Term) (select : Bool) : Term.TermElabM Expr := do
  let book ← Term.elabTerm table none
  let ty ← whnf (← inferType book)
  unless ty.isForall do throwError "expected an address book projection"
  let σ := ty.bindingDomain!
  let nat := mkConst ``Nat
  unless ← isDefEq ty (← mkArrow σ (← mkArrow nat nat)) do
    throwError "expected a Nat[address] projection"
  let methods ← Term.elabTermEnsuringType ds (mkApp (mkConst ``List [.zero]) (mkApp (mkConst ``Endpoint) σ))
  let events ← Term.elabTermEnsuringType es (mkApp (mkConst ``List [.zero]) (mkConst ``Event))
  Term.synthesizeSyntheticMVarsNoPostponing
  let methods ← elements (← instantiateMVars methods)
  let events ← elements (← instantiateMVars events)
  let book ← instantiateMVars book
  withLocalDeclD `state σ fun state => withLocalDeclD `ctx (mkConst ``DSL.Fixed.Context) fun ctx => do
    let mut rows := #[]
    let mut ids := #[]
    for d in methods, i in [:methods.size] do
      let plan := propose state ctx book events d
      if select then
        if (← observing? plan).isSome then ids := ids.push i
      else
        rows := rows.push (← plan)
    if select then return toExpr ids.toList
    mkListLit (mkConst ``Update.Plan) rows.toList

elab "infer_address_moves " ds:term " using " book:term " with_events " es:term : term =>
  infer ds book es true

elab "infer_move_plans " ds:term " using " book:term " with_events " es:term : term =>
  infer ds book es false

end FormalEVM.IR.Auto.Batch.AddressMoves
