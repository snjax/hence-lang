import FormalEVM.IR.Auto.InferExchange

/-! Infer a bounded withdrawal specified by per-asset inputs. Expose the
two pure kernels, retain the external query and check every conditional
payment against its input. The ordinary payout inference recovers the
remaining effects and final state from the same symbolic continuation. -/
namespace FormalEVM.IR.Auto.Imbalance
open DSL.Fixed Lean Meta Elab Inference Update

structure Plan where
  flag : Nat
  querySlot : Nat
  queryTag : Nat
  params : List Source
  reserves : List Source
  amounts : List Source
  costs : List Source
  tail : Payout.Plan

private def fields (record : Expr) : MetaM (Array Expr) := do
  let .const name _ := (← whnf (← inferType record)).getAppFn |
    throwError "expected a record"
  let names := getStructureFields (← getEnv) name
  if names.isEmpty then throwError "expected a nonempty record"
  names.mapM (fun field => mkProjection record field)

private def words (record : Expr) : MetaM (Array Expr) := do
  let xs ← fields record
  for x in xs do
    unless ← isDefEq (← inferType x) (mkConst ``Nat) do throwError "expected a record of words"
  return xs

private def guarded (amount : Nat) (pay : Flow Unit) : Flow Unit := do
  if amount ≠ 0 then pay

/-- Flatten only after checking each false arm is pure and the branch
condition tests exactly the corresponding amount. The caller then
recognizes the payment requests, including order and amount, from Flow. -/
private def payments (amounts : Array Expr) (term : Expr) : MetaM (Array Expr) := do
  let mut rest := term
  let mut calls := #[]
  for amount in amounts, i in [:amounts.size] do
    let mut step := rest
    if i + 1 < amounts.size then
      let (first, next) ← Exchange.splitBind rest
      step := first
      rest := mkApp next (mkConst ``Unit.unit)
    let some #[_,_,_,yes,_] ← Shared.invocation ``ite step |
      throwError "expected a conditional payment at index {i}"
    unless ← isDefEq step (← mkAppM ``guarded #[amount,yes]) do
      throwError "expected a payment guarded by nonzero input at index {i}"
    calls := calls.push yes
  return calls

private def continuation (env : Payout.Env) (amounts : Array Expr) (net k : Expr) :
    MetaM Expr := do
  let #[balances,fees,indexValue,shares] ← fields net |
    throwError "expected a change record"
  let updated ← words balances
  let charged ← words fees
  unless updated.size == amounts.size && charged.size == amounts.size &&
         (← isDefEq (← inferType shares) (mkConst ``Nat)) &&
         (← isDefEq (← inferType indexValue) (mkConst ``Nat)) do
    throwError "change outputs do not match input width"
  let temps := env.temps ++ updated ++ charged ++ #[indexValue,shares]
  let unit := mkConst ``Unit.unit
  let (limit, next) ← Exchange.splitBind (mkApp k net)
  let (retire, next) ← Exchange.splitBind (mkApp next unit)
  let (series, final) ← Exchange.splitBind (mkApp next unit)
  let sends := #[retire] ++ (← payments amounts series)
  -- Preserve call boundaries. In particular an empty payment followed by
  -- a two-call branch must never turn into two independently guarded sends.
  let ks ← sends.mapM fun send => do
    let call ← whnf send
    unless call.isAppOf ``Flow.call do throwError "expected a single payment call"
    return mkLambda `_ .default (mkConst ``Unit) call
  Payout.walk {env with temps} limit (ks.push final).toList

private def infer (ramp burn : Name) (env : Payout.Env) (term supply amp : Expr) : MetaM Expr := do
  let (guard, next) ← Exchange.splitBind term
  let flag ← Exchange.flag env.ctx env.slots guard
  let (read, next) ← Exchange.splitBind (mkApp next (mkConst ``Unit.unit))
  let (slot, tag) ← Calls.read0 env.slots read
  let (a, next) ← Exchange.splitBind (mkApp next supply)
  let params ← Shared.operands env.ctx env.slots ramp a
  let (op, k) ← Exchange.splitBind (mkApp next amp)
  let kernel ← Exchange.partialArg op
  let some #[balances,requested,factor,fee,admin,total] ← Shared.invocation burn kernel |
    throwError "expected computation by {burn}"
  unless (← isDefEq factor amp) && (← isDefEq total supply) do
    throwError "unexpected computation inputs"
  let amounts ← words requested
  let reserves ← words balances
  unless reserves.size == amounts.size && amounts.size + 1 == env.args.size do
    throwError "expected one input per reserve and one maximum"
  let src := sources env.ctx env.args env.slots #[]
  let reserveRefs ← src reserves
  let amountRefs ← src amounts
  let costs ← src #[fee,admin]
  let result ← whnf (← inferType kernel)
  withLocalDeclD `net result.appArg! fun net => do
    let tail ← continuation {env with temps := #[supply]} amounts net k
    mkAppM ``Plan.mk #[toExpr flag,toExpr slot,tag,toExpr params.toList,toExpr reserveRefs.toList,
      toExpr amountRefs.toList,toExpr costs.toList,tail]

elab "infer_imbalance " ds:term " selecting " ks:term " using " enc:term
    " with_kernels " a:ident ", " b:ident : term => do
  let ramp ← realizeGlobalConstNoOverloadWithInfo a
  let burn ← realizeGlobalConstNoOverloadWithInfo b
  withSelection ds enc (some ks) fun state ctx encode slots methods => do
    let #[d] := methods | throwError "expected one withdrawal action"
    let d := d.consumeMData
    unless d.isAppOfArity ``action 4 do throwError "expected a Fixed action"
    let inputs ← elements (← mkAppM ``Header.layout #[← mkAppM ``Endpoint.header #[d]])
    for input in inputs do
      unless (← whnf input).isConstOf ``Atom.uint do throwError "expected unsigned inputs"
    withLocalDeclsD (inputs.map fun _ => (`arg,fun _ => pure (mkConst ``Nat))) fun args => do
      let mut fn := mkApp2 d.appArg! state ctx
      let mut xs ← mkListLit (mkConst ``Nat) args.toList
      for f in (← elements d.appFn!.appArg!) do
        fn := mkApp fn (← mkAppM ``Field.decode #[f,xs])
        let n := (← elements (← mkAppM ``Field.layout #[f])).size
        xs ← mkAppM ``List.drop #[toExpr n,xs]
      withLocalDeclD `supply (mkConst ``Nat) fun supply =>
        withLocalDeclD `amp (mkConst ``Nat) fun amp =>
          infer ramp burn ⟨ctx,encode,d,args,slots,#[],#[]⟩ fn supply amp

end FormalEVM.IR.Auto.Imbalance
