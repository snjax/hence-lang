import Hence.IR.Auto.InferQueries
import Hence.DSL.UInt

/-! Symbolically evaluate checked Option functions, including nested
records of words. Inputs and outputs are flattened in declaration order.
Guards and both sides of each dynamic choice are kept in the plans.
The result is a scheduling hint, never a hypothesis of a bytecode proof. -/
namespace Hence.IR.Auto.ProductPlan
open DSL.Fixed Lean Meta Elab Update

inductive Step where
  | calc (op : Test)
  | distance (a b : Source)
  | kernel (fn : PureQuery.Call)
  | outputs (head : String) (args : List Source) (size : Nat)
  | field (base index : Nat)
  | test (op : Test) (positive branch : Bool)
  deriving ToExpr

instance : Lean.ToJson Step where
  toJson
    | .calc op => Json.mkObj [("calc", op.json)]
    | .distance x y => Json.mkObj [("distance", toJson [x.json,y.json])]
    | .kernel fn => Json.mkObj [("call", toJson fn)]
    | .outputs head args size => Json.mkObj [("outputs", toJson (head,args.map Source.json,size))]
    | .field base i => Json.mkObj [("field", toJson (base,i))]
    | .test op pos branch => Json.mkObj [("test",toJson (op.json,pos,branch))]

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
  let e ← if e.isAppOfArity ``DSL.UInt.subExact 3 then unfoldDefinition e else pure e
  if e.isAppOf ``HSub.hSub && e.appFn!.appArg!.isAppOf ``Max.max then
    let m := e.appFn!.appArg!
    let x := m.appFn!.appArg!
    let y := m.appArg!
    unless ← isDefEq arg (← mkAppM ``distance #[x,y]) do
      throwError "expected the distance between two words"
    return (steps.push (.distance (← s.word x) (← s.word y)),.temp steps.size)
  return (steps,← s.word arg)

private def comparison (s : PureQuery.Scope) (term : Expr) : MetaM (Test × Bool) := do
  let p := term.consumeMData
  unless p.isAppOf ``Eq || p.isAppOf ``Ne || p.isAppOf ``LT.lt || p.isAppOf ``LE.le do
    throwError "unsupported checked condition {term}"
  let x := p.appFn!.appArg!
  unless ← isDefEq (← inferType x) (mkConst ``Nat) do throwError "expected a word comparison"
  let a ← s.word x
  let b ← s.word p.appArg!
  if p.isAppOf ``Eq then return (.eq a b,true)
  if p.isAppOf ``Ne then return (.eq a b,false)
  if p.isAppOf ``LT.lt then return (.lt a b,true)
  if p.isAppOf ``LE.le then return (.le a b,true)
  throwError "unsupported checked condition {term}"

-- One temporary number per emitted step. Control and operand-only steps
-- never produce words visible to a following Lean binder.
private def pad (s : PureQuery.Scope) (size : Nat) : PureQuery.Scope :=
  {s with temps := s.temps ++ Array.replicate (size - s.temps.size) (mkConst ``Unit.unit)}

private partial def collect (s : PureQuery.Scope) (e : Expr) (ks : List Expr)
    (steps : Array Step) (sizes : List Nat) (depth : Nat := 0) : MetaM (Array Expr) := do
  let kernel := fun e : Expr => s.heads.contains (e.getAppFn.constName?.getD .anonymous)
  let e ← PureQuery.expose e fun e =>
    e.isAppOf ``Bind.bind || e.isAppOf ``Pure.pure || e.isAppOf ``Option.some ||
    e.isAppOf ``guard || e.isAppOf ``ite ||
    e.isAppOf ``DSL.Checked.add || e.isAppOf ``DSL.Checked.sub ||
    e.isAppOf ``DSL.Checked.mul || e.isAppOf ``DSL.Checked.div || kernel e
  let resume := fun (s : PureQuery.Scope) (v : Expr) (steps : Array Step) => do
    if let k :: ks := ks then return ← collect s (mkApp k v) ks steps sizes depth
    let outputs ← (← flatten v).mapM s.word
    return #[← mkAppM ``Plan.mk #[toExpr sizes,toExpr steps.toList,toExpr outputs.toList]]
  if e.isAppOf ``Bind.bind then return ← collect s e.appFn!.appArg! (e.appArg! :: ks) steps sizes depth
  if e.isAppOf ``Pure.pure || e.isAppOf ``Option.some then return ← resume s e.appArg! steps
  if e.isAppOf ``ite then
    let p := e.appFn!.appFn!.appFn!.appArg!
    if !p.hasFVar then
      let decision ← whnf (← mkDecide p)
      if decision.isConstOf ``Bool.true then return ← collect s e.appFn!.appArg! ks steps sizes depth
      if decision.isConstOf ``Bool.false then return ← collect s e.appArg! ks steps sizes depth
    if depth ≥ 8 then throwError "product exceeds 8 levels of dynamic branching"
    let (op, pos) ← comparison s p
    let s := pad s (steps.size + 1)
    let left ← collect s e.appFn!.appArg! ks (steps.push (.test op pos true)) sizes (depth+1)
    let right ← collect s e.appArg! ks (steps.push (.test op (!pos) true)) sizes (depth+1)
    return left ++ right
  if e.isAppOf ``guard then
    let (op, pos) ← comparison s e.appFn!.appArg!
    return ← resume (pad s (steps.size+1)) (mkConst ``Unit.unit) (steps.push (.test op pos false))
  if kernel e then
    let τ ← whnf (← inferType e)
    unless τ.isAppOf ``Option do throwError "expected a partial calculation"
    unless ← isDefEq τ.appArg! (mkConst ``Nat) do
      let args ← (← e.getAppArgs.mapM flatten).flatten.mapM s.word
      return ← withLocalDeclD `tuple τ.appArg! fun x => do
        let outputs ← flatten x
        if outputs.isEmpty then throwError "empty product kernel"
        let mut next := steps.push (.outputs e.getAppFn.constName!.toString args.toList outputs.size)
        for i in [1:outputs.size] do next := next.push (.field steps.size i)
        resume {s with temps := s.temps ++ outputs} x next
  let steps ← if kernel e then pure (steps.push (.kernel (← s.call e))) else do
    let (steps,a) ← word s steps e.appFn!.appArg!
    let (steps,b) ← word s steps e.appArg!
    let op := if e.isAppOf ``DSL.Checked.add then Test.add
              else if e.isAppOf ``DSL.Checked.sub then Test.sub
              else if e.isAppOf ``DSL.Checked.mul then Test.mul else Test.div
    pure (steps.push (.calc (op a b)))
  let s := pad s (steps.size - 1)
  withLocalDeclD `result (mkConst ``Nat) fun x =>
    resume {s with temps := s.temps.push x} x steps

private def plans (fn : Ident) (ks : Array Ident) : Term.TermElabM (Array Expr) := do
  let heads ← ks.mapM fun name => realizeGlobalConstNoOverloadWithInfo name
  let f := mkConst (← realizeGlobalConstNoOverloadWithInfo fn)
  forallTelescope (← inferType f) fun xs result => do
    unless result.isAppOf ``Option do throwError "expected an Option result"
    let groups ← xs.mapM fun x => do flatten x
    let params := groups.flatten
    let args := (Array.range params.size).zip params
    withLocalDeclD `ctx (mkConst ``DSL.Fixed.Context) fun ctx =>
      collect {ctx,heads,params,args,slots := #[]} (mkAppN f xs) [] #[] (groups.map Array.size).toList

elab "infer_product " fn:ident " kernels " "[" ks:ident,* "]" : term => do
  let #[x] ← plans fn ks.getElems | throwError "expected a single path, use infer_products for branches"
  return x

elab "infer_products " fn:ident " kernels " "[" ks:ident,* "]" : term => do
  mkListLit (mkConst ``Plan) (← plans fn ks.getElems).toList

end Hence.IR.Auto.ProductPlan
