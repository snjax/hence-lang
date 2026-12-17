import FormalEVM.IR.Auto.InferUpdates
import FormalEVM.DSL.Fixed.Transfer

/-! Untrusted lowering for pair grants and delegated moves in a mixed Fixed API.
Column 2 identifies the pair for the account emitter, independent of the scalar
prefix. Replay must check the real storage layout against the original endpoint. -/
namespace FormalEVM.IR.Auto.Batch.PairMoves
open DSL.Fixed Lean Meta Elab Inference

private structure Scope where
  state : Expr
  ctx : Expr
  book : Expr
  pairs : Expr
  events : Array Expr

private def assign (pairs : Nat → Nat → Nat) (owner spender value x y : Nat) : Nat :=
  if x = owner ∧ y = spender then value else pairs x y

/-- Compare complete functions on symbolic inputs. Checking only the written
cell would miss a second update or a reset of all unrelated permissions. -/
private def Scope.checkState (env : Scope) (post funds limits : Expr) : MetaM Unit := do
  let some name := (← inferType env.state).constName? | throwError "expected a state record"
  let decls ← getEnv
  unless isStructure decls name do throwError "expected a state record"
  let mut foundBook := false
  let mut foundPairs := false
  for field in getStructureFields decls name do
    let some proj := getProjFnForField? decls name field | throwError "missing projection {field}"
    let before ← mkAppM proj #[env.state]
    let after ← mkAppM proj #[post]
    if ← isDefEq (← inferType before) (mkConst ``Nat) then
      unless ← isDefEq before after do throwError "pair operation changes scalar field {field}"
    else if !foundBook && (← isDefEq before env.book) then
      unless ← isDefEq after funds do throwError "unexpected balance update at {field}"
      foundBook := true
    else if !foundPairs && (← isDefEq before env.pairs) then
      unless ← isDefEq after limits do throwError "unexpected permission update at {field}"
      foundPairs := true
    else throwError "unsupported state field {field}"
  unless foundBook && foundPairs do throwError "expected one balance book and one pair table"

private def Scope.finish (env : Scope) (d : Expr) (args : Array Expr) (body funds limits : Expr)
    (tests : List Update.Test) (value : Update.Source) : MetaM Expr := do
  let result ← whnf body
  unless result.isAppOf ``Flow.done do throwError "expected a direct local result"
  let r := result.appArg!
  unless (← elements (← mkAppM ``Result.values #[r])).isEmpty do
    throwError "unexpected explicit result in pair operation"
  env.checkState (← mkAppM ``Result.state #[r]) funds limits
  let logs ← Update.emissions env.ctx args r
  for log in (← elements logs) do
    let event ← mkAppM ``Update.Emission.event #[log]
    unless ← env.events.anyM (isDefEq event) do throwError "undeclared event in pair operation"
  mkAppM ``Update.Plan.mk #[← mkAppM ``Endpoint.header #[d], toExpr tests,
    toExpr [(2, value)], logs]

private def Scope.propose (env : Scope) (d : Expr) : MetaM Expr := do
  let d := d.consumeMData
  unless d.isAppOfArity ``action 4 || d.isAppOfArity ``ackAction 4 do
    throwError "expected a local action with no output or a bool acknowledgement"
  let address := mkApp (mkConst ``Field.scalar) (mkConst ``Atom.address)
  let uint := mkApp (mkConst ``Field.scalar) (mkConst ``Atom.uint)
  let delegated ← isDefEq d.appFn!.appArg! (← mkListLit (mkConst ``Field) [address,address,uint])
  unless delegated || (← isDefEq d.appFn!.appArg! (← mkListLit (mkConst ``Field) [address,uint])) do
    throwError "expected (address, uint256) or (address, address, uint256)"
  let nat := mkConst ``Nat
  let decls := Array.replicate (if delegated then 3 else 2) (`arg,fun _ => pure nat)
  withLocalDeclsD decls fun args => do
    let sender := mkApp (mkConst ``Context.sender) env.ctx
    let call := mkAppN d.appArg! (#[env.state,env.ctx] ++ args)
    let body := (← zetaReduce call.headBeta).headBeta.consumeMData
    if !delegated then
      let granted := mkApp4 (mkConst ``assign) env.pairs sender args[0]! args[1]!
      return ← env.finish d args body env.book granted [] (.arg 1)
    -- Indexed pseudo-slots are snapshots, including on self-transfer. Prefix
    -- guards cannot introduce temporaries because the debit result uses temp 0.
    let available := mkApp2 env.pairs args[0]! sender
    let cells := #[mkApp env.book args[0]!, mkApp env.book args[1]!, available]
    Update.withTemps env.ctx args cells #[] body
      (fun locals guards body => do
        unless locals.isEmpty do throwError "expected comparisons before a delegated move"
        unless body.isAppOf ``Bind.bind do throwError "expected a checked move"
        let step := body.appFn!.appArg!.consumeMData
        let move := mkApp4 (mkConst ``transferUnits) env.book args[0]! args[1]! args[2]!
        unless step.isAppOf ``liftM && step.appArg!.consumeMData.isAppOfArity ``transferUnits 4 &&
            (← isDefEq step.appArg! move) do
          throwError "expected a move from owner to recipient for the delegated amount"
        withLocalDeclD `moved (← mkArrow nat nat) fun moved => do
          let masked := mkApp2 (mkConst ``finiteDebit) available args[2]!
          Update.withPrefix env.ctx args #[available,masked] (mkApp body.appArg! moved)
              fun temps tests result => do
            let op ← match tests with
              | #[.sub (.slot 0) (.arg 2)] => pure Update.Test.sub
              | #[.sub (.slot 0) (.slot 1)] => pure Update.Test.subFinite
              | _ => throwError "expected a checked debit of the caller's permission"
            let limits := mkApp4 (mkConst ``assign) env.pairs args[0]! sender temps[0]!
            env.finish d args result moved limits (guards.toList ++ [op (.slot 2) (.arg 2)]) (.temp 0))
      (fun op => pure (op.consumeMData.isAppOfArity ``transferUnits 4))

private def infer (ds table pairs es : Term) (select : Bool) : Term.TermElabM Expr := do
  let book ← Term.elabTerm table none
  let ty ← whnf (← inferType book)
  unless ty.isForall do throwError "expected a balance projection"
  let σ := ty.bindingDomain!
  let nat := mkConst ``Nat
  let balances ← mkArrow nat nat
  unless ← isDefEq ty (← mkArrow σ balances) do throwError "expected a Nat[address] projection"
  let limits ← Term.elabTermEnsuringType pairs (← mkArrow σ (← mkArrow nat balances))
  let methods ← Term.elabTermEnsuringType ds (mkApp (mkConst ``List [.zero]) (mkApp (mkConst ``Endpoint) σ))
  let events ← Term.elabTermEnsuringType es (mkApp (mkConst ``List [.zero]) (mkConst ``Event))
  Term.synthesizeSyntheticMVarsNoPostponing
  let methods ← elements (← instantiateMVars methods)
  let events ← elements (← instantiateMVars events)
  let book ← instantiateMVars book
  let limits ← instantiateMVars limits
  withLocalDeclD `state σ fun state => withLocalDeclD `ctx (mkConst ``DSL.Fixed.Context) fun ctx => do
    let env : Scope := ⟨state,ctx,mkApp book state,mkApp limits state,events⟩
    let mut rows := #[]
    let mut ids := #[]
    for d in methods, i in [:methods.size] do
      let plan := env.propose d
      if select then
        if (← observing? plan).isSome then ids := ids.push i
      else
        rows := rows.push (← plan)
    if select then return toExpr ids.toList
    mkListLit (mkConst ``Update.Plan) rows.toList

elab "infer_pair_moves " ds:term " using " book:term " with_pairs " pairs:term
    " with_events " es:term : term => infer ds book pairs es true

elab "infer_pair_plans " ds:term " using " book:term " with_pairs " pairs:term
    " with_events " es:term : term => infer ds book pairs es false

end FormalEVM.IR.Auto.Batch.PairMoves
