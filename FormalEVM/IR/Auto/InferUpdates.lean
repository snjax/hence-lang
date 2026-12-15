import FormalEVM.IR.Auto.Inference
import FormalEVM.DSL.Fixed.Protocol
import FormalEVM.DSL.Checked
import Lean

/-! Untrusted lowering for local Fixed actions. Apply each source lambda to a
free state, context and arguments. Compare both encodings on these same symbols,
so declaration positions, field names and argument names need not match.
The independent lifter and replay_guarded check the linked bytes against the
original endpoints, not against these candidate plans. -/
namespace FormalEVM.IR.Auto.Update
open DSL.Fixed Lean Meta Elab Inference

inductive Source where
  | arg (index : Nat)
  | temp (index : Nat)
  | slot (index : Nat)
  | lit (value : Nat)
  | caller
  | time
  deriving Repr, ToExpr

inductive Test where
  | eq (lhs rhs : Source)
  | lt (lhs rhs : Source)
  | le (lhs rhs : Source)
  | add (lhs rhs : Source)
  | sub (lhs rhs : Source)
  deriving Repr, ToExpr

structure Emission where
  event : Event
  values : List Source
  deriving Repr

structure Plan where
  header : Header
  tests : List Test
  writes : List (Nat × Source)
  logs : List Emission
  deriving Repr

private structure Scope where
  ctx : Expr
  args : Array Expr
  slots : Array Expr
  temps : Array Expr

private def Scope.source (env : Scope) (e : Expr) : MetaM Source := do
  for x in env.temps, i in [:env.temps.size] do
    if ← isDefEq e x then return .temp i
  for arg in env.args, i in [:env.args.size] do
    if ← isDefEq e arg then return .arg i
  if ← isDefEq e (mkApp (mkConst ``Context.sender) env.ctx) then return .caller
  if ← isDefEq e (mkApp (mkConst ``Context.time) env.ctx) then return .time
  if let some n ← getNatValue? (← whnf e) then
    unless n < 2^256 do throwError "update literal exceeds one word"
    return .lit n
  let mut found := none
  for slot in env.slots, i in [:env.slots.size] do
    if ← isDefEq slot e then
      if found.isSome then throwError "ambiguous storage source {e}"
      found := some i
  let some k := found | throwError "unsupported update source {e}"
  return .slot k

private partial def Scope.conditions (env : Scope) (p : Expr) : MetaM (List Test) := do
  let p := p.consumeMData
  if p.isAppOf ``And then
    return (← env.conditions p.appFn!.appArg!) ++ (← env.conditions p.appArg!)
  let op ← if p.isAppOf ``Eq then pure Test.eq
           else if p.isAppOf ``LT.lt then pure Test.lt
           else if p.isAppOf ``LE.le then pure Test.le
           else throwError "unsupported update requirement {p}"
  let x := p.appFn!.appArg!
  unless ← isDefEq (← inferType x) (mkConst ``Nat) do
    throwError "expected a Nat comparison, got {p}"
  return [op (← env.source x) (← env.source p.appArg!)]

/-- Bind each intermediate once to a fresh symbol. Preserve source order
even for unused results, which can still reject the entire transition. -/
private partial def Scope.lower (env : Scope) (encode d term : Expr)
    (tests : Array Test := #[]) : MetaM Expr := do
  let body := (← zetaReduce term.headBeta).headBeta.consumeMData
  if body.isAppOf ``Bind.bind then
    let guard := body.appFn!.appArg!.consumeMData
    if guard.isAppOf ``DSL.Fixed.require then
      return ← env.lower encode d (mkApp body.appArg! (mkConst ``Unit.unit))
        (tests ++ (← env.conditions guard.appFn!.appArg!).toArray)
    unless guard.isAppOf ``liftM do
      throwError "expected require or checked arithmetic before a local update, got {guard}"
    let op := guard.appArg!.consumeMData
    let step ← if op.isAppOfArity ``DSL.Checked.add 2 then pure Test.add
               else if op.isAppOfArity ``DSL.Checked.sub 2 then pure Test.sub
               else throwError "expected Checked.add or Checked.sub, got {op}"
    let t := step (← env.source op.appFn!.appArg!) (← env.source op.appArg!)
    return ← withLocalDeclD `tmp (mkConst ``Nat) fun x =>
      Scope.lower {env with temps := env.temps.push x} encode d
        (mkApp body.appArg! x) (tests.push t)
  let result ← whnf body
  unless result.isAppOf ``Flow.done do
    throwError "expected an unconditional local result after checks, got {body}"
  let r := result.appArg!
  unless (← elements (← mkAppM ``Result.values #[r])).isEmpty do
    throwError "unexpected return values in a Fixed action"
  let post ← elements (mkApp encode (← mkAppM ``Result.state #[r]))
  unless post.size == env.slots.size do throwError "state-dependent storage width"
  let mut writes := #[]
  for old in env.slots, new in post, i in [:post.size] do
    unless ← isDefEq old new do writes := writes.push (i, ← env.source new)
  let mut logs := #[]
  for l in (← elements (← mkAppM ``Result.logs #[r])) do
    let event ← mkAppM ``DSL.Fixed.Log.event #[l]
    let values ← elements (← mkAppM ``DSL.Fixed.Log.values #[l])
    let fields ← values.mapM env.source
    let event ← whnf event
    if event.hasFVar then throwError "expected a static event signature"
    logs := logs.push (← mkAppM ``Emission.mk #[event,toExpr fields.toList])
  if logs.size > 1 then throwError "expected at most one event per update"
  if writes.isEmpty then throwError "no encoded state change in local update"
  let events ← mkListLit (mkConst ``Emission) logs.toList
  let header ← mkAppM ``Endpoint.header #[d]
  mkAppM ``Plan.mk #[header,toExpr tests.toList,toExpr writes.toList,events]

/-- Lower the continuation of an acknowledged call using the same rules,
symbols and simultaneous writes as a standalone local action. -/
def lowerContinuation (ctx encode d term : Expr) (args slots : Array Expr) : MetaM Expr :=
  Scope.lower ⟨ctx,args,slots,#[]⟩ encode d term

private def inferUpdate (state ctx encode d : Expr) (slots : Array Expr) : MetaM Expr := do
  let d := d.consumeMData
  unless d.isAppOfArity ``action 4 do throwError "expected a Fixed action, got {d}"
  let fields ← elements d.appFn!.appArg!
  for field in fields do
    let ty ← whnf field
    unless ty.isAppOf ``Field.scalar && ((← whnf ty.appArg!).isConstOf ``Atom.uint ||
        (← whnf ty.appArg!).isConstOf ``Atom.address) do
      throwError "expected a uint256 or address input, got {field}"
  let decls := fields.map fun _ => (`arg,fun _ => pure (mkConst ``Nat))
  withLocalDeclsD decls fun args =>
    lowerContinuation ctx encode d (mkAppN d.appArg! (#[state,ctx] ++ args)) args slots

private def elaborateUpdates (ds encoder : Term) (ks : Option Term) : Term.TermElabM Expr := do
  let encode ← Term.elabTerm encoder none
  let ty ← whnf (← inferType encode)
  unless ty.isForall do throwError "expected a storage encoder"
  let σ := ty.bindingDomain!
  let methods ← Term.elabTermEnsuringType ds (mkApp (mkConst ``List [.zero]) (mkApp (mkConst ``Endpoint) σ))
  Term.synthesizeSyntheticMVarsNoPostponing
  let mut methods ← elements (← instantiateMVars methods)
  if let some ks := ks then
    let ks ← Term.elabTermEnsuringType ks (mkApp (mkConst ``List [.zero]) (mkConst ``Nat))
    Term.synthesizeSyntheticMVarsNoPostponing
    let mut selected := #[]
    for k in (← elements (← instantiateMVars ks)) do
      let some i ← getNatValue? k | throwError "expected a static method index"
      let some d := methods[i]? | throwError "missing action at index {i}"
      selected := selected.push d
    methods := selected
  withLocalDeclD `state σ fun state => withLocalDeclD `ctx (mkConst ``DSL.Fixed.Context) fun ctx => do
    let slots ← elements (mkApp encode state)
    let rows ← methods.mapM fun d => inferUpdate state ctx encode d slots
    mkListLit (mkConst ``Plan) rows.toList

elab "infer_updates " ds:term " using " enc:term : term =>
  elaborateUpdates ds enc none
elab "infer_updates " ds:term " selecting " ks:term " using " enc:term : term =>
  elaborateUpdates ds enc (some ks)

end FormalEVM.IR.Auto.Update
