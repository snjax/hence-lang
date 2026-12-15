import FormalEVM.IR.Auto.InferQueries

/-! Symbolically evaluate straight-line Option functions, including nested
records of words. Inputs and outputs are flattened in declaration order.
Only operations and explicit opaque callees receive fresh identities.
The result is a scheduling hint, never a hypothesis of a bytecode proof. -/
namespace FormalEVM.IR.Auto.ProductPlan
open DSL.Fixed Lean Meta Elab Update

inductive Step where
  | calc (op : Test)
  | distance (a b : Source)
  | kernel (fn : PureQuery.Call)
  deriving ToExpr

instance : Lean.ToJson Step where
  toJson
    | .calc op => Json.mkObj [("calc", op.json)]
    | .distance x y => Json.mkObj [("distance", toJson [x.json,y.json])]
    | .kernel fn => Json.mkObj [("call", toJson fn)]

structure Plan where
  sizes : List Nat
  steps : List Step
  results : List Source

instance : Lean.ToJson Plan where
  toJson p := Json.mkObj [("sizes",toJson p.sizes), ("steps",toJson p.steps),
    ("results",toJson (p.results.map Source.json))]

private partial def flatten (e : Expr) : MetaM (Array Expr) := do
  let ty ← whnf (← inferType e)
  if ty.isConstOf ``Nat then return #[e]
  let .const name _ := ty | throwError "expected a simple product of words, got {ty}"
  unless isStructure (← getEnv) name do throwError "expected a word or record, got {ty}"
  let mut result := #[]
  for field in getStructureFields (← getEnv) name do
    result := result ++ (← flatten (← mkProjection e field))
  return result

private def distance (a b : Nat) := max a b - min a b

private def word (s : PureQuery.Scope) (steps : Array Step) (arg : Expr) :
    MetaM (Array Step × Source) := do
  let e := arg.consumeMData
  if e.isAppOf ``HSub.hSub && e.appFn!.appArg!.isAppOf ``Max.max then
    let m := e.appFn!.appArg!
    let x := m.appFn!.appArg!
    let y := m.appArg!
    unless ← isDefEq arg (← mkAppM ``distance #[x,y]) do
      throwError "expected the distance between two words"
    return (steps.push (.distance (← s.word x) (← s.word y)),.temp steps.size)
  return (steps,← s.word arg)

private partial def collect (s : PureQuery.Scope) (e : Expr) (ks : List Expr)
    (steps : Array Step) (sizes : List Nat) : MetaM Expr := do
  let kernel := fun e : Expr => s.heads.contains (e.getAppFn.constName?.getD .anonymous)
  let e ← PureQuery.expose e fun e =>
    e.isAppOf ``Bind.bind || e.isAppOf ``Pure.pure || e.isAppOf ``Option.some ||
    e.isAppOf ``DSL.Checked.add || e.isAppOf ``DSL.Checked.sub ||
    e.isAppOf ``DSL.Checked.mul || e.isAppOf ``DSL.Checked.div || kernel e
  let resume := fun (s : PureQuery.Scope) (v : Expr) (steps : Array Step) => do
    if let k :: ks := ks then return ← collect s (mkApp k v) ks steps sizes
    let outputs ← (← flatten v).mapM s.word
    mkAppM ``Plan.mk #[toExpr sizes,toExpr steps.toList,toExpr outputs.toList]
  if e.isAppOf ``Bind.bind then return ← collect s e.appFn!.appArg! (e.appArg! :: ks) steps sizes
  if e.isAppOf ``Pure.pure || e.isAppOf ``Option.some then return ← resume s e.appArg! steps
  let steps ← if kernel e then pure (steps.push (.kernel (← s.call e))) else do
    let (steps,a) ← word s steps e.appFn!.appArg!
    let (steps,b) ← word s steps e.appArg!
    let op := if e.isAppOf ``DSL.Checked.add then Test.add
              else if e.isAppOf ``DSL.Checked.sub then Test.sub
              else if e.isAppOf ``DSL.Checked.mul then Test.mul else Test.div
    pure (steps.push (.calc (op a b)))
  -- Distance steps are pure operands. They do not introduce Lean binders.
  let temps := s.temps ++ Array.replicate (steps.size - 1 - s.temps.size) (mkConst ``Unit.unit)
  withLocalDeclD `result (mkConst ``Nat) fun x =>
    resume {s with temps := temps.push x} x steps

elab "infer_product " fn:ident " kernels " "[" ks:ident,* "]" : term => do
  let heads ← ks.getElems.mapM fun name => realizeGlobalConstNoOverloadWithInfo name
  let f := mkConst (← realizeGlobalConstNoOverloadWithInfo fn)
  forallTelescope (← inferType f) fun xs result => do
    unless result.isAppOf ``Option do throwError "expected an Option result"
    let groups ← xs.mapM fun x => do flatten x
    let params := groups.flatten
    let args := (Array.range params.size).zip params
    withLocalDeclD `ctx (mkConst ``DSL.Fixed.Context) fun ctx =>
      collect {ctx,heads,params,args,slots := #[]} (mkAppN f xs) [] #[] (groups.map Array.size).toList

end FormalEVM.IR.Auto.ProductPlan
