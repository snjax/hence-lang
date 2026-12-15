import FormalEVM.IR.Auto.InferExchange

/-! Untrusted lowering of an indexed deposit. Keep the pure amplification,
initial invariant and mint computations as explicit kernel boundaries.
Inspect the zero and nonzero arms on fresh symbols, then reuse the payout
walker for the limit, issuer, checked supply update and committed effect. -/
namespace FormalEVM.IR.Auto.Deposit
open DSL.Fixed Lean Meta Elab Inference Update

structure Plan where
  flag : Nat
  rate : List Source
  params : List Source
  supply : Nat × Nat
  reserves : List Source
  credits : List (Nat × Calls.Plan)
  admin : Source
  tail : Payout.Plan

def Plan.json (p : Plan) (post : Json) : Json := Json.mkObj [
  ("flag", toJson p.flag), ("rate", toJson (p.rate.map Source.json)),
  ("params", toJson (p.params.map Source.json)), ("supply", toJson p.supply),
  ("reserves", toJson (p.reserves.map Source.json)), ("credits", toJson p.credits),
  ("admin", p.admin.json), ("steps", toJson (p.tail.steps.map Payout.Step.json)),
  ("post", post)]

open Exchange (splitBind partialArg)

private def fields (e : Expr) : MetaM (Array Expr) := do
  let .const ty _ := (← whnf (← inferType e)).getAppFn |
    throwError "expected a record, got {e}"
  (getStructureFields (← getEnv) ty).mapM (fun field => mkProjection e field)

private def ratio (env : Payout.Env) (term : Expr) : MetaM (List Source) := do
  let (product, cont) ← splitBind (← partialArg term)
  let some #[x,y] ← Shared.invocation ``DSL.Checked.mul product |
    throwError "expected a checked product in the rate"
  withLocalDeclD `product (mkConst ``Nat) fun v => do
    let some #[p,d] ← Shared.invocation ``DSL.Checked.div (mkApp cont v) |
      throwError "expected a checked division in the rate"
    unless ← isDefEq p v do throwError "expected division of the checked product"
    return (← sources env.ctx #[] env.slots #[] #[x,y,d]).toList

/-- Lean distributes the continuation of a conditional bind over both
branches. Rejoin them only when the entire continuation agrees. -/
private def zeroBranch (term : Expr) : MetaM (Expr × Expr × Expr) := do
  let e := (← zetaReduce term.headBeta).headBeta.consumeMData
  unless e.isAppOf ``ite do throwError "expected a branch on zero"
  let cond := e.getAppArgs[1]!.consumeMData
  unless cond.isAppOf ``Eq && (← isDefEq cond.appArg! (toExpr (0 : Nat))) do
    throwError "expected equality to zero"
  let (yes, left) ← splitBind e.appFn!.appArg!
  let (no, right) ← splitBind e.appArg!
  unless ← isDefEq yes (← mkAppM ``Flow.done #[toExpr (0 : Nat)]) do
    throwError "expected a zero result without external effects"
  unless ← isDefEq left right do throwError "different continuations after zero test"
  return (cond.appFn!.appArg!, no, right)

private def opening (fn : Name) (e amp supply : Expr) : MetaM (Expr × Expr) := do
  let (word, op, next) ← zeroBranch e
  unless ← isDefEq word supply do throwError "expected a branch on zero supply"
  let some #[reserves,a] ← Shared.invocation fn (← partialArg op) |
    throwError "expected {fn} on old reserves and amplification"
  unless ← isDefEq a amp do throwError "different amplification in initial invariant"
  return (reserves, next)

private def gated (supply n : Nat) : Flow Unit := DSL.Fixed.require (supply ≠ 0 ∨ n > 0)
private def increase (old received : Nat) : Flow Nat := do
  return ← DSL.Checked.add old received

private def credit (env : Payout.Env) (supply old term : Expr) : MetaM Expr := do
  let (guard, next) ← splitBind term
  let (amount, op, afterCredit) ← zeroBranch (mkApp next (mkConst ``Unit.unit))
  let #[.arg k] ← sources env.ctx env.args env.slots #[] #[amount] |
    throwError "expected a calldata contribution"
  unless ← isDefEq guard (← mkAppM ``gated #[supply,amount]) do
    throwError "expected a nonzero contribution on bootstrap"
  let plan ← Calls.inspect env.slots env.ctx amount op
  withLocalDeclD `actual (mkConst ``Nat) fun actual => do
    unless ← isDefEq (mkApp afterCredit actual) (← mkAppM ``increase #[old,actual]) do
      throwError "expected the checked reserve increase by actual credit"
  mkAppM ``Prod.mk #[toExpr k,plan]

private def collect (env : Payout.Env) (supply incoming : Expr) (old words : Array Expr) :
    MetaM (Expr × Expr) := do
  let mut body := incoming
  let mut credits := #[]
  for x in old, u in words do
    let (step, next) ← splitBind body
    credits := credits.push (← credit env supply x step)
    body := mkApp next u
  let result ← whnf body
  unless result.isAppOf ``Flow.done do throwError "unexpected operation after collection"
  let updated ← fields result.appArg!
  unless updated.size == words.size do throwError "mismatched reserve counts"
  for u in words, y in updated do
    unless ← isDefEq u y do throwError "collection order differs from reserve order"
  return (← mkListLit (← inferType credits[0]!) credits.toList, result.appArg!)

private def extract (ramp invFn mint : Name) (env : Payout.Env) (term : Expr) : MetaM Expr := do
  let (guard, next) ← splitBind term
  let liveSlot ← Exchange.flag env.ctx env.slots guard
  let (fee, next) ← splitBind (mkApp next (mkConst ``Unit.unit))
  let rateArgs ← ratio env fee
  let nat := mkConst ``Nat
  withLocalDeclsD (#[`rate,`amp,`supply,`d0].map fun t => (t,fun _ => pure nat)) fun v => do
    let #[rate,amp,supply,d0] := v | unreachable!
    let (amplify, next) ← splitBind (mkApp next rate)
    let params ← Shared.operands env.ctx env.slots ramp amplify
    let (query, next) ← splitBind (mkApp next amp)
    let (target, tag) ← Calls.read0 env.slots query
    let (reserves, next) ← opening invFn (mkApp next supply) amp supply
    let old ← fields reserves
    let n := old.size
    unless 0 < n && env.args.size == n+1 do throwError "expected one amount per reserve and a limit"
    let slots ← sources env.ctx #[] env.slots #[] old
    let (incoming, next) ← splitBind (mkApp next d0)
    withLocalDeclsD (old.map fun _ => (`updated,fun _ => pure nat)) fun words => do
      let (credits, updated) ← collect env supply incoming old words
      let (kernel, next) ← splitBind (mkApp next updated)
      let op ← partialArg kernel
      let some #[b,u,a,r,admin,s,d] ← Shared.invocation mint op |
        throwError "expected a checked change kernel {mint}"
      for x in #[b,u,a,r,s,d], y in #[reserves,updated,amp,rate,supply,d0] do
        unless ← isDefEq x y do throwError "unexpected operand of the change kernel"
      let #[charge] ← sources env.ctx #[] env.slots #[] #[admin] | unreachable!
      withLocalDeclD `change (← whnf (← inferType op)).appArg! fun change => do
        let #[balances,fees,value,shares] ← fields change |
          throwError "expected resulting reserves, fees, invariant and shares"
        let xs ← fields balances
        let ys ← fields fees
        unless xs.size == n && ys.size == n do throwError "inconsistent change dimensions"
        let temps := #[supply] ++ xs ++ ys ++ #[value,shares]
        let tail ← Payout.walk {env with temps} (mkApp next change)
        mkAppM ``Plan.mk #[toExpr liveSlot,toExpr rateArgs,toExpr params.toList,
          ← mkAppM ``Prod.mk #[toExpr target,tag],toExpr slots.toList,credits,toExpr charge,tail]

elab "infer_deposit " ds:term " selecting " ks:term " using " enc:term
    " with_kernels " a:ident ", " b:ident ", " c:ident : term => do
  let ramp ← realizeGlobalConstNoOverloadWithInfo a
  let invFn ← realizeGlobalConstNoOverloadWithInfo b
  let mint ← realizeGlobalConstNoOverloadWithInfo c
  withSelection ds enc (some ks) fun state ctx encode slots methods => do
    let #[d] := methods | throwError "expected one deposit action"
    let d := d.consumeMData
    unless d.isAppOfArity ``action 4 do throwError "expected a Fixed action"
    let fields ← elements d.appFn!.appArg!
    let layout ← elements (← mkAppM ``Header.layout #[← mkAppM ``Endpoint.header #[d]])
    for atom in layout do
      unless (← whnf atom).isConstOf ``Atom.uint do throwError "expected unsigned inputs"
    withLocalDeclsD (layout.map fun _ => (`arg,fun _ => pure (mkConst ``Nat))) fun args => do
      let mut fn := mkApp2 d.appArg! state ctx
      let mut xs ← mkListLit (mkConst ``Nat) args.toList
      for f in fields do
        fn := mkApp fn (← mkAppM ``Field.decode #[f,xs])
        let n := (← elements (← mkAppM ``Field.layout #[f])).size
        xs ← mkAppM ``List.drop #[toExpr n,xs]
      extract ramp invFn mint ⟨ctx,encode,d,args,slots,#[],#[]⟩ fn

end FormalEVM.IR.Auto.Deposit
