import FormalEVM.DSL.Fixed.Send
import FormalEVM.EVM.Keccak
import FormalEVM.IR.Auto.Inference
import Lean

/-! Untrusted lowering for one strict token call per action. Plans describe
the requested call and the local result on success. They assume no token
behaviour. The bytecode checker must compare with the original endpoints. -/
namespace FormalEVM.IR.Auto

structure SendPlan where
  name : String
  target : Nat
  tag : Nat
  args : List String
  types : List String
  writes : List (Nat × String)
  caller : Option Nat := none
  deriving Repr, DecidableEq

namespace SendPlan
open DSL.Fixed Lean Meta Elab Inference

def exportPlans (plans : List SendPlan) : IO Unit := do
  let rows := plans.map fun p => Json.mkObj <| [
    ("name", toJson p.name), ("target", toJson p.target), ("tag", toJson p.tag),
    ("args", toJson p.args), ("types", toJson p.types), ("writes", toJson p.writes)] ++
    (match p.caller with | none => [] | some i => [("caller", toJson i)])
  IO.println (toJson rows).compress

private def position (slots : Array Expr) (addr : Expr) : MetaM Nat := do
  let mut pos := none
  for old in slots, i in [:slots.size] do
    if ← isDefEq old addr then
      if pos.isSome then throwError "ambiguous address slot {addr}"
      pos := some i
  let some i := pos | throwError "expected an address in storage, got {addr}"
  return i

private def authority (slots : Array Expr) (ctx p : Expr) : MetaM Nat := do
  let p := p.consumeMData
  let sender := mkApp (mkConst ``Context.sender) ctx
  if p.isAppOf ``Eq then
    if ← isDefEq p.appArg! sender then return ← position slots p.appFn!.appArg!
    if ← isDefEq p.appFn!.appArg! sender then return ← position slots p.appArg!
  throwError "expected msg.sender = a stored address, got {p}"

private def parameter (params : Array Expr) (a : Expr) : MetaM String := do
  for arg in params, i in [:params.size] do
    if ← isDefEq a arg then return "arg" ++ toString i
  throwError "expected a uint256 input, got {a}"

/-- Use the actual outbound signature to distinguish address positions from
the amount. Do not forward a uint256 as an unchecked address. -/
private def argument (ctx : Expr) (params : Array Expr) (field a : Expr) : MetaM String := do
  let field ← whnf field
  if field.isAppOf ``Field.scalar then
    let atom ← whnf field.appArg!
    if atom.isConstOf ``Atom.uint then return ← parameter params a
    if atom.isConstOf ``Atom.address then
      if ← isDefEq a (mkApp (mkConst ``Context.self) ctx) then return "self"
      if ← isDefEq a (mkApp (mkConst ``Context.sender) ctx) then return "sender"
  throwError "unsupported token call argument {a} for {field}"

/-- State is committed only once, after a successful reply. Compare on
symbolic entry values even if the local result was computed before the call. -/
private def changes (slots params : Array Expr) (encode cont : Expr) :
    MetaM (List (Nat × String)) := do
  let done ← whnf (mkApp cont (mkConst ``Unit.unit))
  unless done.isAppOf ``Flow.done do
    throwError "expected a direct return or update after one token call"
  let r := done.appArg!
  unless (← elements (← mkAppM ``Result.logs #[r])).isEmpty &&
      (← elements (← mkAppM ``Result.values #[r])).isEmpty do
    throwError "unexpected events or return values after token call"
  let post ← elements (mkApp encode (← mkAppM ``Result.state #[r]))
  unless post.size == slots.size do throwError "state-dependent storage width"
  let mut writes := []
  for before in slots, after in post, i in [:slots.size] do
    unless ← isDefEq before after do
      unless writes.isEmpty do throwError "expected at most one slot update"
      writes := [(i, ← parameter params after)]
  return writes

private def normalize (e : Expr) : MetaM Expr := do
  return (← zetaReduce e.headBeta).headBeta.consumeMData

private def infer? (state ctx encode : Expr) (slots : Array Expr) (d : Expr) :
    MetaM (Option Expr) := do
  let d := d.consumeMData
  unless (d.find? fun e => e.isConstOf ``transfer || e.isConstOf ``transferFrom ||
      e.isConstOf ``send).isSome do return none
  unless d.isAppOfArity ``action 4 do throwError "expected a Fixed action for a token call"
  let inputs ← elements d.appFn!.appArg!
  for field in inputs do
    let ty ← whnf field
    unless ty.isAppOf ``Field.scalar && (← whnf ty.appArg!).isConstOf ``Atom.uint do
      throwError "expected a uint256 input for a token action, got {field}"
  let decls := inputs.map fun _ => (`arg,fun _ => pure (mkConst ``Nat))
  withLocalDeclsD decls fun params => do
    let mut body ← normalize (mkAppN d.appArg! (#[state,ctx] ++ params))
    let mut caller := none
    if body.isAppOf ``Bind.bind then
      let pre := body.appFn!.appArg!.consumeMData
      if pre.isAppOf ``DSL.Fixed.require then
        caller := some (← authority slots ctx pre.appFn!.appArg!)
        body ← normalize (mkApp body.appArg! (mkConst ``Unit.unit))
    if body.isAppOf ``Bind.bind then
      let pre ← whnf body.appFn!.appArg!
      if pre.isAppOf ``Flow.done then
        body ← normalize (mkApp body.appArg! pre.appArg!)
    unless body.isAppOf ``Bind.bind do throwError "expected one token call followed by a local result"
    let call := body.appFn!.appArg!.consumeMData
    unless call.isAppOfArity ``transfer 3 || call.isAppOfArity ``transferFrom 4 do
      throwError "expected a direct transfer or transferFrom"
    let flow ← whnf call
    unless flow.isAppOf ``Flow.call do throwError "expected a token request"
    let req := flow.appFn!.appArg!
    let target ← position slots (← mkAppM ``Request.target #[req])
    let header ← whnf (← mkAppM ``Request.method #[req])
    if header.hasFVar then throwError "expected a static token call signature"
    let fields ← elements (← mkAppM ``Header.inputs #[header])
    let values ← elements (← mkAppM ``Request.args #[req])
    unless fields.size == values.size do throwError "token call arity mismatch"
    let args ← (fields.zip values).mapM fun (field,a) => argument ctx params field a
    let tag ← mkAppM ``EVM.methodID #[← mkAppM ``Header.canonical #[header]]
    let writes ← changes slots params encode body.appArg!
    let name ← mkAppM ``Header.name #[← mkAppM ``Endpoint.header #[d]]
    let types := List.replicate inputs.size Atom.uint.abi
    return some (← mkAppM ``SendPlan.mk #[name,toExpr target,tag,toExpr args.toList,
      toExpr types,toExpr writes,toExpr caller])

elab "infer_sends " ds:term " using " enc:term : term => do
  let encode ← Term.elabTerm enc none
  let ty ← whnf (← inferType encode)
  unless ty.isForall do throwError "expected a storage encoder"
  let σ := ty.bindingDomain!
  let methods ← Term.elabTermEnsuringType ds (mkApp (mkConst ``List [.zero]) (mkApp (mkConst ``Endpoint) σ))
  Term.synthesizeSyntheticMVarsNoPostponing
  let methods ← elements (← instantiateMVars methods)
  withLocalDeclD `state σ fun state => withLocalDeclD `ctx (mkConst ``DSL.Fixed.Context) fun ctx => do
    let slots ← elements (mkApp encode state)
    let rows ← methods.filterMapM fun d => infer? state ctx encode slots d
    mkListLit (mkConst ``SendPlan) rows.toList

end SendPlan
end FormalEVM.IR.Auto
