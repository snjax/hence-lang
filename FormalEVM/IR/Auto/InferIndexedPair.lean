import FormalEVM.IR.Auto.InferMixedQueries

/-! Recover the common partial computation of a quote and a transition.
Both endpoints must bind the same word pair on the same symbolic state,
context and arguments, after the same signed index check. The transition's
continuation is separate. Its certification still sees the whole method. -/
namespace FormalEVM.IR.Auto.IndexedPair
open DSL.Fixed Lean Meta Elab Inference

structure Path where
  steps : List MixedQuery.Step
  outputs : Nat × Nat
  deriving Repr, Lean.ToJson

structure Plan where
  queryName : String
  actionName : String
  inputs : List String
  extra : Nat
  disabled : Option Nat
  indexArg : Nat
  project : Nat
  paths : List Path
  deriving Repr, Lean.ToJson

private def path (scope : PureQuery.Scope) (term : Expr) : MetaM Expr :=
  MixedQuery.collectWith (fun s result steps => do
    let .temp a ← s.word (← mkAppM ``Prod.fst #[result]) | throwError "expected a computed output"
    let .temp b ← s.word (← mkAppM ``Prod.snd #[result]) | throwError "expected a computed output"
    mkAppM ``Path.mk #[← mkListLit (mkConst ``MixedQuery.Step) steps.toList, toExpr (a,b)])
    scope term [] #[]

private def binding (e : Expr) : MetaM (Expr × Expr) := do
  let body ← PureQuery.expose e (·.isAppOf ``Bind.bind)
  return (body.appFn!.appArg!.consumeMData,body.appArg!)

private def flagSlot (s : PureQuery.Scope) (condition : Expr) : MetaM Nat := do
  let p := condition.consumeMData
  unless p.isAppOf ``Eq && p.appArg!.consumeMData.isConstOf ``Bool.true do
    throwError "expected a boolean guard"
  let neg := p.appFn!.appArg!.consumeMData
  unless neg.isAppOf ``Bool.not do throwError "expected a negative boolean guard"
  let pred ← mkEq neg.appArg! (mkConst ``Bool.true)
  let v ← mkAppM ``ite #[pred, mkNatLit 1, mkNatLit 0]
  let .slot k ← s.word v | throwError "expected a boolean storage guard"
  return k

private def lower (s : PureQuery.Scope) (name : Expr) (inputs : List String)
    (viewTerm actionTerm actionName : Expr) (extra : Nat) : MetaM Expr := do
  let (test, cont) ← binding viewTerm
  unless test.isAppOf ``liftM && test.appArg!.consumeMData.isAppOf ``index do
    throwError "expected an initial signed index check"
  let op := test.appArg!.consumeMData
  let some pos := s.params.idxOf? op.appFn!.appArg!.consumeMData
    | throwError "expected an ABI index"
  let some n ← getNatValue? (← whnf op.appArg!) | throwError "expected a static index bound"
  unless 0 < n && n ≤ 32 && inputs.count "int128" == 1 do
    throwError "expected one bounded index with at most 32 cases"
  let (pre, nextK) ← binding actionTerm
  let (disabled, check, updateK) ← if pre.isAppOf ``DSL.Fixed.require then do
      let k ← flagSlot s pre.appFn!.appArg!
      let (check, updateK) ← binding (mkApp nextK (mkConst ``Unit.unit))
      pure (some k, check, updateK)
    else pure (none, pre, nextK)
  unless ← isDefEq test check do throwError "different index checks"
  withLocalDeclD `key (mkConst ``Nat) fun key => do
    let (shared, project) ← binding (mkApp cont key)
    let (shared', _) ← binding (mkApp updateK key)
    let pairTy ← mkAppM ``Prod #[mkConst ``Nat,mkConst ``Nat]
    unless ← isDefEq (← inferType shared) (← mkAppM ``Flow #[pairTy]) do
      throwError "expected a Flow returning two words"
    unless ← isDefEq shared shared' do throwError "different computations at the shared entry"
    let field ← withLocalDeclD `output pairTy fun v => do
      for p in [``Prod.fst,``Prod.snd], i in [:2] do
        let done ← mkAppM ``Flow.done #[← mkAppM p #[v]]
        if ← isDefEq (mkApp project v) done then return i
      throwError "expected an unmodified projection of the pair"
    let rows ← (Array.range n).mapM fun i => path s (shared.replaceFVar key (mkNatLit i))
    mkAppM ``Plan.mk #[name,actionName,toExpr inputs,toExpr extra,toExpr disabled,
      toExpr pos,toExpr field,← mkListLit (mkConst ``Path) rows.toList]

elab "infer_indexed_pair " ds:term " selecting " indices:term " using " enc:term
    " kernels " "[" names:ident,* "]" : term => do
  let heads ← names.getElems.mapM fun name => realizeGlobalConstNoOverloadWithInfo name
  Update.withSelection ds enc (some indices) fun state ctx _ slots methods => do
    let #[q,a] := methods | throwError "expected one query and one action"
    let a := a.consumeMData
    unless a.isAppOfArity ``action 4 do throwError "expected a Fixed action"
    let scope : PureQuery.Scope := {ctx, heads, slots, args := #[], params := #[]}
    PureQuery.withView scope state q fun s name inputs term => do
      let fields ← elements a.appFn!.appArg!
      let viewFields ← elements q.consumeMData.appFn!.appFn!.appArg!
      unless fields.size ≥ viewFields.size do throwError "missing shared ABI fields"
      for f in fields, i in [:fields.size] do
        let expected ← if let some v := viewFields[i]? then pure v
                       else mkAppM ``Field.scalar #[mkConst ``Atom.uint]
        unless ← isDefEq f expected do throwError "incompatible action input"
      let n := fields.size - viewFields.size
      withLocalDeclsD ((Array.range n).map fun _ => (`arg, fun _ => pure (mkConst ``Nat))) fun more => do
        let body := mkAppN a.appArg! (#[state,ctx] ++ s.params ++ more)
        lower s name inputs term body a.appFn!.appFn!.appArg! n

end FormalEVM.IR.Auto.IndexedPair
