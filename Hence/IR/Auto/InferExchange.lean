import Hence.IR.Auto.InferPayout
import Hence.IR.Auto.InferKernel

/-! Infer a bounded pair action. The only opaque boundaries are the
amplification and normalized pricing routines; the fee, rate, settlement
and event formulas are recovered from the actual continuation on each
distinct pair. These are untrusted hints for the indexed bytecode replay. -/
namespace Hence.IR.Auto.Exchange
open DSL.Fixed Lean Meta Elab Inference Update

structure Branch where
  i : Nat
  j : Nat
  credit : Calls.Plan
  tail : Payout.Plan

structure Plan where
  flag : Nat
  params : List Source
  amount : Nat
  reserves : List Source
  cases : List Branch

def splitBind (term : Expr) : MetaM (Expr × Expr) := do
  let some xs ← Shared.invocation ``Bind.bind term |
    throwError "expected a sequential operation, got {term}"
  return (xs[xs.size - 2]!.consumeMData, xs.back!)

def partialArg (e : Expr) : MetaM Expr := do
  unless e.isAppOf ``liftM && (← whnf (← inferType e.appArg!)).isAppOf ``Option do
    throwError "expected a lifted Option computation"
  return e.appArg!.consumeMData

private def checkedIndex (e arg : Expr) : MetaM Nat := do
  let op ← partialArg e
  unless op.isAppOfArity ``DSL.Fixed.index 2 && (← isDefEq op.appFn!.appArg! arg) do
    throwError "expected a signed calldata index"
  let some n ← getNatValue? (← whnf op.appArg!) | throwError "expected a fixed index bound"
  return n

private def encoded (b : Bool) : Nat := if b then 1 else 0
private def live (b : Bool) : Flow Unit := DSL.Fixed.require (!b)
private def distinct (i j : Nat) : Flow Unit := DSL.Fixed.require (i ≠ j)

def flag (ctx : Expr) (slots : Array Expr) (e : Expr) : MetaM Nat := do
  unless e.isAppOf ``DSL.Fixed.require do throwError "expected a boolean lock check"
  let condition := e.appFn!.appArg!.consumeMData
  unless condition.isAppOf ``Eq && condition.appFn!.appArg!.isAppOf ``Bool.not do
    throwError "expected a negative boolean check, got {condition}"
  let b := condition.appFn!.appArg!.appArg!
  unless ← isDefEq e (← mkAppM ``live #[b]) do throwError "expected a negative boolean guard"
  let #[.slot k] ← sources ctx #[] slots #[] #[← mkAppM ``encoded #[b]] |
    throwError "expected a stored lock flag"
  return k

private def pricing (env : Payout.Env) (fn norm : Name) (i j amp received term gross : Expr) :
    MetaM (Array Source × Expr × Expr) := do
  let (op, afterPair) ← splitBind term
  let (normalize, next) ← splitBind (← partialArg op)
  let some #[b] ← Shared.invocation norm normalize | throwError "expected {norm}"
  let .const ty _ := (← whnf (← inferType b)).getAppFn |
    throwError "expected a record of reserves"
  let fields ← (getStructureFields (← getEnv) ty).mapM (fun field => mkProjection b field)
  let reserves ← sources env.ctx #[] env.slots #[] fields
  let α ← whnf (← inferType normalize)
  unless α.isAppOf ``Option do throwError "expected checked reserve normalization"
  withLocalDeclD `normalized α.appArg! fun reservesAtRate => do
    let (kernel, next) ← splitBind (mkApp next reservesAtRate)
    let some #[xp, a, u, v, x, raw] ← Shared.invocation fn kernel |
      throwError "expected pricing by {fn}"
    unless (← isDefEq xp reservesAtRate) && (← isDefEq a amp) && (← isDefEq u i) &&
        (← isDefEq v j) && (← isDefEq x received) && (← isDefEq raw (toExpr false)) do
      throwError "unexpected operands in normalized price"
    if next.containsFVar reservesAtRate.fvarId! then throwError "normalized reserves escape the kernel"
    return (reserves,mkApp next gross,afterPair)

private def infer (ramp norm fn : Name) (state ctx encode d : Expr)
    (slots : Array Expr) : MetaM Expr := do
  unless d.isAppOfArity ``action 4 do throwError "expected a Fixed action"
  let types := [``Atom.int128,``Atom.int128,``Atom.uint,``Atom.uint]
  let fields ← types.mapM fun t => mkAppM ``Field.scalar #[mkConst t]
  unless ← isDefEq d.appFn!.appArg! (← mkListLit (mkConst ``Field) fields) do
    throwError "expected two signed indices and two unsigned inputs"
  withLocalDeclsD (#[``Int,``Int,``Nat,``Nat].map fun t => (`arg,fun _ => pure (mkConst t))) fun args =>
    withLocalDeclsD (#[`i,`j,`amp,`received,`gross].map fun k => (k,fun _ => pure (mkConst ``Nat))) fun vars => do
      let #[i,j,amp,received,gross] := vars | unreachable!
      let unit := mkConst ``Unit.unit
      let (guard, next) ← splitBind (mkAppN d.appArg! (#[state,ctx] ++ args))
      let k ← flag ctx slots guard
      let (first, next) ← splitBind (mkApp next unit)
      let (second, next) ← splitBind (mkApp next i)
      let n ← checkedIndex first args[0]!
      unless (← checkedIndex second args[1]!) == n && 2 ≤ n && n ≤ slots.size do
        throwError "expected matching nontrivial index bounds"
      let (diff, next) ← splitBind (mkApp next j)
      unless ← isDefEq diff (← mkAppM ``distinct #[i,j]) do throwError "expected distinct indices"
      let (a, next) ← splitBind (mkApp next unit)
      let params ← Shared.operands ctx slots ramp a
      let (credit, next) ← splitBind (mkApp next amp)
      let #[amount] ← (#[2,3] : Array Nat).filterM fun r =>
          pure (credit.containsFVar args[r]!.fvarId!) |
        throwError "expected exactly one calldata amount in incoming transfer"
      let env : Payout.Env := ⟨ctx,encode,d,#[i,j,args[2]!,args[3]!],slots,#[received,gross],#[]⟩
      let (reserves, tail, final) ← pricing env fn norm i j amp received (mkApp next received) gross
      unless reserves.size == n do throwError "expected one reserve per input index"
      let mut cases := #[]
      for u in [:n] do
        for v in [:n] do
          if u == v then continue
          let atPair := fun (e : Expr) => e.replaceFVars #[i,j] #[mkNatLit u,mkNatLit v]
          let collect ← Calls.inspect slots ctx args[amount]! (atPair credit)
          let body ← Payout.walk env (atPair tail) [atPair final]
          cases := cases.push (← mkAppM ``Branch.mk #[toExpr u,toExpr v,collect,body])
      mkAppM ``Plan.mk #[toExpr k,toExpr params.toList,toExpr amount,toExpr reserves.toList,
        ← mkListLit (mkConst ``Branch) cases.toList]

elab "infer_exchange " ds:term " selecting " ks:term " using " enc:term
    " with_kernels " a:ident ", " b:ident ", " c:ident : term => do
  let ramp ← realizeGlobalConstNoOverloadWithInfo a
  let norm ← realizeGlobalConstNoOverloadWithInfo b
  let fn ← realizeGlobalConstNoOverloadWithInfo c
  withSelection ds enc (some ks) fun state ctx encode slots methods => do
    let #[d] := methods | throwError "expected one indexed action"
    infer ramp norm fn state ctx encode d.consumeMData slots

elab "infer_exchange " ds:term " using " enc:term
    " with_kernels " a:ident ", " b:ident ", " c:ident : term => do
  let ramp ← realizeGlobalConstNoOverloadWithInfo a
  let norm ← realizeGlobalConstNoOverloadWithInfo b
  let fn ← realizeGlobalConstNoOverloadWithInfo c
  Payout.locate ds enc "exchange" fun state ctx encode d slots =>
    infer ramp norm fn state ctx encode d slots

elab "infer_exchanges " ds:term " using " enc:term
    " with_kernels " a:ident ", " b:ident ", " c:ident : term => do
  let ramp ← realizeGlobalConstNoOverloadWithInfo a
  let norm ← realizeGlobalConstNoOverloadWithInfo b
  let fn ← realizeGlobalConstNoOverloadWithInfo c
  Payout.locateMany ds enc ``Plan fun state ctx encode d slots =>
    infer ramp norm fn state ctx encode d slots

end Hence.IR.Auto.Exchange
