import FormalEVM.IR.Auto.InferQueries
import FormalEVM.IR.Auto.InferCalls

/-! Untrusted lowering of straight-line Fixed queries crossing a read barrier.
Keep a fresh result number for every partial computation. In particular a
checked expression is never floated across a query, even if its inputs are
already available. Matching kernels and external sites are linked separately. -/
namespace FormalEVM.IR.Auto.MixedQuery
open DSL.Fixed Lean Meta Elab

inductive Step where
  | kernel (c : PureQuery.Call)
  | calc (op : Update.Test)
  | read (slot tag : Nat)
  deriving Repr

instance : Lean.ToJson Step where
  toJson
    | .kernel c => Json.mkObj [("call", toJson c)]
    | .calc op => Json.mkObj [("calc", op.json)]
    | .read slot tag => Json.mkObj [("read", toJson (slot, tag))]

structure Plan where
  name : String
  inputs : List String
  steps : List Step
  result : Nat
  deriving Repr, Lean.ToJson

private def arithmetic (e : Expr) : Bool :=
  e.isAppOf ``DSL.Checked.add || e.isAppOf ``DSL.Checked.sub ||
  e.isAppOf ``DSL.Checked.mul || e.isAppOf ``DSL.Checked.div

private def done (e : Expr) : Bool :=
  e.isAppOf ``Pure.pure || e.isAppOf ``Option.some || e.isAppOf ``Flow.done

/-- Inline nested sequences of Option and Flow, leaving the supplied opaque
kernel boundaries intact. Only words cross into the stack plan. Pure tuples
are passed through to the caller and projected by PureQuery.Scope.call. -/
partial def collectWith {α : Type} [Inhabited α]
    (accept : PureQuery.Scope → Expr → Array Expr → MetaM α)
    (s : PureQuery.Scope) (term : Expr) (ks : List Expr) (steps : Array Expr) : MetaM α := do
  let kernel := fun e : Expr => s.heads.contains (e.getAppFn.constName?.getD .anonymous)
  let e ← PureQuery.expose term fun e =>
    e.isAppOf ``Bind.bind || e.isAppOf ``liftM || done e || kernel e ||
    e.isAppOf ``Flow.call || e.isAppOf ``readWord || arithmetic e || e.isAppOf ``ite ||
    e.isAppOf ``guard
  if e.isAppOf ``ite then
    -- A closed choice may select an operation itself (a function passed
    -- into a vector map) or the result of a partial calculation.
    let args := e.getAppArgs
    unless args.size ≥ 5 do throwError "expected a complete conditional"
    let dec ← whnf (← mkDecide args[1]!)
    let choice ← if dec.isConstOf ``Bool.true then pure args[3]!
      else if dec.isConstOf ``Bool.false then pure args[4]!
      else throwError "expected a static choice"
    return ← collectWith accept s (mkAppN choice (args.extract 5 args.size)) ks steps
  if e.isAppOf ``Bind.bind then
    return ← collectWith accept s e.appFn!.appArg! (e.appArg! :: ks) steps
  if e.isAppOf ``liftM then return ← collectWith accept s e.appArg! ks steps
  let resume := fun (s : PureQuery.Scope) (v : Expr) (steps : Array Expr) => do
    match ks with
    | k :: tail => collectWith accept s (mkApp k v) tail steps
    | [] => accept s v steps
  if e.isAppOf ``guard then
    let test ← whnf (← mkDecide e.appFn!.appArg!)
    unless test.isConstOf ``Bool.true do throwError "expected a statically true guard"
    return ← resume s (mkConst ``Unit.unit) steps
  if done e then return ← resume s e.appArg! steps
  let step ← if kernel e then
      mkAppM ``Step.kernel #[toExpr (← s.call e)]
    else if arithmetic e then
      let test ← Update.calculation s.ctx s.params s.slots s.temps e
      mkAppM ``Step.calc #[toExpr test]
    else do
      let (slot,tag) ← Calls.read0 s.slots e
      mkAppM ``Step.read #[toExpr slot,tag]
  withLocalDeclD `result (mkConst ``Nat) fun x =>
    resume {s with temps := s.temps.push x} x (steps.push step)

def collect (s : PureQuery.Scope) (term : Expr) (ks : List Expr)
    (steps : Array Expr) : MetaM (Array Expr × Nat) :=
  collectWith (fun scope v trace => do
    let .temp i ← scope.word v | throwError "expected a computed result"
    return (trace,i)) s term ks steps

/-- A strict plan may also describe a pure kernel or a standalone read.
Discovery follows the mixed scheduler: a kernel, consecutive reads, and
a checked arithmetic reply returning its last temporary. -/
def path (discover : Bool) (s : PureQuery.Scope) (term : Expr) : MetaM (Array Expr × Nat) := do
  let (steps,result) ← collect s term [] #[]
  if discover then
    let (before, tail) := steps.toList.span fun e => !e.isAppOf ``Step.read
    let after := tail.dropWhile fun e => e.isAppOf ``Step.read
    unless before.any (·.isAppOf ``Step.kernel) && after.length < tail.length &&
        !after.isEmpty && after.all (·.isAppOf ``Step.calc) && result + 1 == steps.size do
      throwError "expected kernel, consecutive reads and checked reply"
  return (steps,result)

private def infer (discover : Bool) (s : PureQuery.Scope) (name : Expr) (inputs : List String) (term : Expr) :
    MetaM Expr := do
  unless inputs.all (· == "uint256") do throwError "expected unsigned mixed query inputs"
  let (steps,result) ← path discover s term
  mkAppM ``Plan.mk #[name,toExpr inputs,← mkListLit (mkConst ``Step) steps.toList,toExpr result]

elab "infer_mixed_queries " ds:term " selecting " indices:term " using " enc:term
    " kernels " "[" names:ident,* "]" : term => do
  let heads ← names.getElems.mapM fun name => realizeGlobalConstNoOverloadWithInfo name
  PureQuery.select ds enc indices heads ``Plan (infer false)

private def detect (ds enc : Term) (names : Array Ident) (plan : Option Name) :
    Term.TermElabM Expr := do
  let heads ← names.mapM fun name => realizeGlobalConstNoOverloadWithInfo name
  PureQuery.discover ds enc heads plan fun s state d => PureQuery.withView s state d (infer true)

elab "infer_mixed_query_rows " ds:term " using " enc:term " kernels " "[" names:ident,* "]" : term =>
  detect ds enc names.getElems none

elab "infer_mixed_queries " ds:term " using " enc:term " kernels " "[" names:ident,* "]" : term =>
  detect ds enc names.getElems (some ``Plan)

end FormalEVM.IR.Auto.MixedQuery
