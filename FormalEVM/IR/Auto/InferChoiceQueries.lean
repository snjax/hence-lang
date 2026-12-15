import FormalEVM.IR.Auto.InferMixedQueries

/-! A boolean control word gives two possible source traces. Specialize
the control before opening Option and Flow binds, with shared fresh symbols
for the other ABI words. The emitter only merges compatible traces. -/
namespace FormalEVM.IR.Auto.ChoiceQuery
open DSL.Fixed Lean Meta Elab Inference

structure Path where
  steps : List MixedQuery.Step
  result : Nat
  deriving Repr, Lean.ToJson

structure Plan where
  name : String
  width : Nat
  flag : Nat
  off : Path
  on : Path
  deriving Repr, Lean.ToJson

private inductive Input where
  | flag
  | word
  | vector (size : Nat)

private def applyArgs (entry : Expr) (inputs : Array Input)
    (words : Array Expr) (flag : Bool) : MetaM Expr := do
  let mut term := entry
  let mut pos := 0
  for input in inputs do
    match input with
    | .flag =>
      term := mkApp term (toExpr flag)
      pos := pos + 1
    | .word =>
      term := mkApp term words[pos]!
      pos := pos + 1
    | .vector n =>
      let vs ← mkArrayLit (mkConst ``Nat) (words.extract pos (pos+n)).toList
      let vector := mkApp4 (mkConst ``Vector.mk [.zero]) (mkConst ``Nat) (mkNatLit n) vs
        (← mkEqRefl (mkNatLit n))
      term := mkApp term vector
      pos := pos + n
  return term

private def infer (discover : Bool) (state ctx : Expr) (slots : Array Expr) (heads : Array Name) (d : Expr) :
    MetaM Expr := do
  let d := d.consumeMData
  unless d.isAppOfArity ``query 5 do throwError "expected a Fixed query"
  unless (← whnf d.appFn!.appArg!).isConstOf ``Atom.uint do
    throwError "expected a Fixed uint256 query"
  let fields ← elements d.appFn!.appFn!.appArg!
  let mut inputs : Array Input := #[]
  let mut width := 0
  let mut flag := none
  for f in fields do
    let ty ← whnf f
    if ty.isAppOf ``Field.vector then
      unless (← whnf ty.appFn!.appArg!).isConstOf ``Atom.uint do throwError "expected unsigned array"
      let some n ← getNatValue? (← whnf ty.appArg!) | throwError "expected fixed array size"
      unless 0 < n && n ≤ 256 do throwError "unsupported array size"
      inputs := inputs.push (.vector n)
      width := width + n
    else if ty.isAppOf ``Field.scalar && (← whnf ty.appArg!).isConstOf ``Atom.uint then
      inputs := inputs.push .word
      width := width + 1
    else if ty.isAppOf ``Field.scalar && (← whnf ty.appArg!).isConstOf ``Atom.bool && flag.isNone then
      flag := some width
      inputs := inputs.push .flag
      width := width + 1
    else throwError "expected unsigned words, fixed arrays and one boolean"
  let some index := flag | throwError "missing ABI choice"
  let decls := (Array.range width).map fun _ => (`arg, fun _ => pure (mkConst ``Nat))
  withLocalDeclsD decls fun params => do
    let args := (Array.range width).zip params
    let scope : PureQuery.Scope := {ctx,heads,slots,args,params}
    let entry := mkApp2 d.appArg! state ctx
    let path := fun b => do
      let term ← applyArgs entry inputs params b
      let (steps, result) ← MixedQuery.path discover scope term
      mkAppM ``Path.mk #[← mkListLit (mkConst ``MixedQuery.Step) steps.toList, toExpr result]
    mkAppM ``Plan.mk #[d.appFn!.appFn!.appFn!.appArg!,toExpr width,toExpr index,← path false,← path true]

elab "infer_choice_queries " ds:term " selecting " indices:term " using " enc:term
    " kernels " "[" names:ident,* "]" : term => do
  let heads ← names.getElems.mapM fun name => realizeGlobalConstNoOverloadWithInfo name
  Update.withSelection ds enc (some indices) fun state ctx _ slots methods => do
    let rows ← methods.mapM (infer false state ctx slots heads)
    mkListLit (mkConst ``Plan) rows.toList

private def detect (ds enc : Term) (names : Array Ident) (plan : Option Name) :
    Term.TermElabM Expr := do
  let heads ← names.mapM fun name => realizeGlobalConstNoOverloadWithInfo name
  PureQuery.discover ds enc heads plan fun s state d => infer true state s.ctx s.slots heads d

elab "infer_choice_query_rows " ds:term " using " enc:term " kernels " "[" names:ident,* "]" : term =>
  detect ds enc names.getElems none

elab "infer_choice_queries " ds:term " using " enc:term " kernels " "[" names:ident,* "]" : term =>
  detect ds enc names.getElems (some ``Plan)

end FormalEVM.IR.Auto.ChoiceQuery
