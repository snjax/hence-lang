import FormalEVM.IR.Auto.InferRemote
import FormalEVM.IR.Auto.InferUpdates

/-! Untrusted lowering for Fixed series of strict word queries.
The physical encoding is applied to a symbolic state. Each call supplies a
fresh symbol, never an assumed value. As with other candidate plans, replay
must check the final bytes against the endpoints independently. -/
namespace FormalEVM.IR.Auto.Series
open DSL.Fixed Lean Meta Elab Inference

structure Plan where
  name : String
  tag : Nat
  arg : String
  owner : Option Nat
  pairs : List (Nat × Nat)
  deriving Repr, Lean.ToJson

private def unique (xs : Array Expr) (x : Expr) : MetaM Nat := do
  let mut pos := none
  for y in xs, i in [:xs.size] do
    if ← isDefEq x y then
      if pos.isSome then throwError "ambiguous series slot for {x}"
      pos := some i
  let some i := pos | throwError "expected a series slot for {x}"
  return i

/-- Expose helper definitions but preserve the original binds. In particular
do not normalize a read bound to a continuation into one opaque Flow.call. -/
private def expose (term : Expr) : MetaM Expr := do
  let mut e := term
  for _ in [:32] do
    e := (← zetaReduce e.headBeta).headBeta.consumeMData
    if e.isAppOf ``Bind.bind || e.isAppOf ``Flow.call || e.isAppOf ``Flow.done then return e
    let some body ← unfoldDefinition? e | return e
    e := body
  throwError "series helper nesting too deep"

private structure Read where
  header : Expr
  arg : String
  target : Nat

private def inspect (slots : Array Expr) (ctx term : Expr) : MetaM Read := do
  let flow ← whnf term
  unless flow.isAppOf ``Flow.call do throwError "expected a series read, got {term}"
  let req := flow.appFn!.appArg!
  let target ← mkAppM ``Request.target #[req]
  let method ← mkAppM ``Request.method #[req]
  let name ← mkAppM ``Header.name #[method]
  let args ← mkAppM ``Request.args #[req]
  let #[value] ← elements args | throwError "expected one series address argument"
  let arg ← if ← isDefEq value (mkApp (mkConst ``Context.self) ctx) then pure "self"
            else if ← isDefEq value (mkApp (mkConst ``Context.sender) ctx) then pure "sender"
            else throwError "expected an address from the call context"
  let header ← RemotePlan.requestHeader name #[.address]
  let strict ← mkAppM ``readWord #[target,name,args,← mkAppM ``Header.inputs #[header]]
  unless ← isDefEq flow strict do throwError "expected a strict one-word view call"
  return ⟨header,arg,← unique slots target⟩

private def plan (d : Expr) (owner : Option Nat) (reads : Array Read) (outputs : Array Nat) :
    MetaM Expr := do
  let some r := reads[0]? | throwError "expected nonempty series"
  unless reads.size == outputs.size do throwError "missing series destination"
  for other in reads do
    unless other.arg == r.arg && (← isDefEq other.header r.header) do
      throwError "expected a common peer interface throughout the series"
  let name ← mkAppM ``Header.name #[← mkAppM ``Endpoint.header #[d]]
  let tag ← mkAppM ``EVM.methodID #[← mkAppM ``Header.canonical #[r.header]]
  let pairs := (reads.map (·.target)).zip outputs
  mkAppM ``Plan.mk #[name,tag,toExpr r.arg,toExpr owner,toExpr pairs.toList]

private def difference (x y : Nat) : Flow Nat := do return ← DSL.Checked.sub x y

/-- The bound is inferred from the guard. Check every valid index on a
symbolic state before allowing base-plus-index addressing in the emitter. -/
private def inspectView (state ctx d : Expr) (slots : Array Expr) : MetaM Expr := do
  let #[field] ← elements d.appFn!.appFn!.appArg! | throwError "expected one series index"
  unless (← isDefEq field (mkApp (mkConst ``Field.scalar) (mkConst ``Atom.uint))) &&
         (← whnf d.appFn!.appArg!).isConstOf ``Atom.uint do
    throwError "expected a uint256 index and output"
  withLocalDeclD `index (mkConst ``Nat) fun arg => do
    let term ← expose (mkApp3 d.appArg! state ctx arg)
    Update.withPrefix ctx #[arg] slots term fun _ tests body => do
      let #[.lt (.arg 0) (.lit n)] := tests | throwError "expected a bounded series index"
      unless 0 < n && n ≤ slots.size do throwError "invalid series bound {n}"
      let mut reads := #[]
      let mut operands := #[]
      for i in [:n] do
        let step ← expose (body.replaceFVar arg (mkNatLit i))
        unless step.isAppOf ``Bind.bind do throwError "expected a bound series read"
        reads := reads.push (← inspect slots ctx step.appFn!.appArg!)
        let index ← withLocalDeclD `reply (mkConst ``Nat) fun x =>
          unique (slots.map (mkApp2 (mkConst ``difference) x)) (mkApp step.appArg! x)
        operands := operands.push index
      plan d none reads operands

/-- Flatten nested monadic helpers in the order they execute. A reply must
flow to exactly one physical slot, without events or other state changes. -/
private partial def collect (ctx encode d : Expr) (slots : Array Expr) (owner : Nat)
    (term : Expr) (ks : List Expr := []) (reads : Array Read := #[])
    (replies : Array Expr := #[]) : MetaM Expr := do
  let e ← expose term
  if e.isAppOf ``Bind.bind then
    return ← collect ctx encode d slots owner e.appFn!.appArg! (e.appArg! :: ks) reads replies
  let flow ← whnf e
  if let k :: rest := ks then
    if flow.isAppOf ``Flow.done then
      return ← collect ctx encode d slots owner (mkApp k flow.appArg!) rest reads replies
    let next ← inspect slots ctx flow
    return ← withLocalDeclD `reply (mkConst ``Nat) fun x =>
      collect ctx encode d slots owner (mkApp k x) rest (reads.push next) (replies.push x)
  unless flow.isAppOf ``Flow.done do throwError "expected a final series update"
  let result := flow.appArg!
  unless (← elements (← mkAppM ``Result.logs #[result])).isEmpty &&
         (← elements (← mkAppM ``Result.values #[result])).isEmpty do
    throwError "expected no events or return values in series update"
  let post ← elements (mkApp encode (← mkAppM ``Result.state #[result]))
  unless post.size == slots.size do throwError "state-dependent storage width"
  let outputs ← replies.mapM (unique post)
  for old in slots, new in post, i in [:slots.size] do
    unless outputs.contains i || (← isDefEq old new) do
      throwError "unrelated storage change at slot {i}"
  plan d (some owner) reads outputs

private def infer (state ctx encode d : Expr) (slots : Array Expr) : MetaM Expr := do
  let d := d.consumeMData
  if d.isAppOfArity ``query 5 then return ← inspectView state ctx d slots
  unless d.isAppOfArity ``action 4 && (← elements d.appFn!.appArg!).isEmpty do
    throwError "expected a parameterless series action"
  let term ← expose (mkApp2 d.appArg! state ctx)
  Update.withPrefix ctx #[] slots term fun _ tests body => do
    let #[.eq .caller (.slot owner)] := tests | throwError "expected a sender check"
    collect ctx encode d slots owner body

elab "infer_series " ds:term " selecting " indices:term " using " enc:term : term => do
  let encode ← Term.elabTerm enc none
  let ty ← whnf (← inferType encode)
  unless ty.isForall do throwError "expected a storage encoder"
  let σ := ty.bindingDomain!
  let methods ← Term.elabTermEnsuringType ds (mkApp (mkConst ``List [.zero]) (mkApp (mkConst ``Endpoint) σ))
  let ks ← Term.elabTermEnsuringType indices (mkApp (mkConst ``List [.zero]) (mkConst ``Nat))
  Term.synthesizeSyntheticMVarsNoPostponing
  let methods ← elements (← instantiateMVars methods)
  let indices ← elements (← instantiateMVars ks)
  withLocalDeclD `state σ fun state => withLocalDeclD `ctx (mkConst ``DSL.Fixed.Context) fun ctx => do
    let slots ← elements (mkApp encode state)
    let rows ← indices.mapM fun k => do
      let some i ← getNatValue? k | throwError "expected a static method index"
      let some d := methods[i]? | throwError "missing series endpoint at index {i}"
      infer state ctx encode d slots
    mkListLit (mkConst ``Plan) rows.toList

end FormalEVM.IR.Auto.Series
