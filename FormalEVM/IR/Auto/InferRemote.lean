import FormalEVM.DSL.Fixed.Read
import FormalEVM.EVM.Keccak
import FormalEVM.IR.Auto.Inference
import Lean

/-! Candidate plans for Fixed endpoints reading one external word. This is
an untrusted producer. In particular, a plan says nothing about which value
the external contract returns or whether the read succeeds. -/
namespace FormalEVM.IR.Auto

structure RemotePlan where
  name : String
  target : Nat
  tag : Nat
  args : List String
  output : Option Nat
  deriving Repr, DecidableEq

namespace RemotePlan
open DSL.Fixed Lean Meta Elab Inference

def exportPlans (plans : List RemotePlan) : IO Unit := do
  let rows := plans.map fun p => Json.mkObj [
    ("name", toJson p.name), ("target", toJson p.target), ("tag", toJson p.tag),
    ("args", toJson p.args), ("output", toJson p.output)]
  IO.println (toJson rows).compress

private def position (slots : Array Expr) (addr : Expr) : MetaM Nat := do
  let mut pos := none
  for old in slots, i in [:slots.size] do
    if ← isDefEq old addr then
      if pos.isSome then throwError "ambiguous remote target {addr}"
      pos := some i
  let some i := pos | throwError "expected a storage slot as remote target, got {addr}"
  return i

/-- A response is a fresh symbol. Compare every encoded output with its
entry value, requiring the unique change to copy that symbol directly. -/
private def destination (slots : Array Expr) (encode cont : Expr) : MetaM Nat :=
  withLocalDeclD `value (mkConst ``Nat) fun x => do
    let done ← whnf (mkApp cont x)
    unless done.isAppOf ``Flow.done do
      throwError "expected a direct update after readWord"
    let r := done.appArg!
    unless (← elements (← mkAppM ``Result.logs #[r])).isEmpty &&
        (← elements (← mkAppM ``Result.values #[r])).isEmpty do
      throwError "expected a readWord update without events or return values"
    let post ← elements (mkApp encode (← mkAppM ``Result.state #[r]))
    unless post.size == slots.size do throwError "state-dependent storage width"
    let mut pos := none
    for before in slots, after in post, i in [:slots.size] do
      unless ← isDefEq before after do
        unless pos.isNone && (← isDefEq after x) do
          throwError "expected a single slot assigned the readWord result"
        pos := some i
    let some i := pos | throwError "readWord result was not stored"
    return i

private def argument (ctx a : Expr) : MetaM String := do
  if ← isDefEq a (mkApp (mkConst ``Context.self) ctx) then return "self"
  if ← isDefEq a (mkApp (mkConst ``Context.sender) ctx) then return "sender"
  throwError "expected self or sender as the readWord argument, got {a}"

/-- Derive the selector from the request actually made by readWord.
Replace the symbolic receiver and address values with closed placeholders;
the canonical signature depends only on the method and argument types. -/
private def selector (method : Expr) (arity : Nat) : MetaM Expr := do
  let method ← whnf method
  if method.hasFVar then throwError "expected a static readWord method name"
  let args := List.replicate arity (0 : Nat)
  let call ← whnf (← mkAppM ``readWord #[mkNatLit 0,method,toExpr args])
  unless call.isAppOf ``Flow.call do throwError "expected a readWord request"
  let header ← mkAppM ``Request.method #[call.appFn!.appArg!]
  mkAppM ``EVM.methodID #[← mkAppM ``Header.canonical #[header]]

private def infer? (state ctx encode : Expr) (slots : Array Expr) (d : Expr) :
    MetaM (Option Expr) := do
  let d := d.consumeMData
  unless (d.find? (·.isConstOf ``readWord)).isSome do return none
  let view := d.isAppOfArity ``query 5
  unless view || d.isAppOfArity ``action 4 do throwError "expected a Fixed endpoint"
  let fields := if view then d.appFn!.appFn!.appArg! else d.appFn!.appArg!
  unless (← elements fields).isEmpty do throwError "expected a zero-input remote endpoint"
  if view && !(← whnf d.appFn!.appArg!).isConstOf ``Atom.uint then
    throwError "expected a uint256 view returning the readWord result"
  let term := mkApp2 d.appArg! state ctx
  let body := (← zetaReduce term.headBeta).headBeta.consumeMData
  unless view || body.isAppOf ``Bind.bind do throwError "expected a readWord binding"
  let call := if view then body else body.appFn!.appArg!.consumeMData
  unless call.isAppOfArity ``readWord 3 do throwError "expected a direct readWord call"
  let target ← position slots call.appFn!.appFn!.appArg!
  let values ← elements call.appArg!
  unless values.size ≤ 1 do throwError "expected at most one readWord argument"
  let args ← values.mapM (argument ctx)
  let tag ← selector call.appFn!.appArg! values.size
  let out ← if view then pure none else some <$> destination slots encode body.appArg!
  let name ← mkAppM ``Header.name #[← mkAppM ``Endpoint.header #[d]]
  return some (← mkAppM ``RemotePlan.mk #[name,toExpr target,tag,toExpr args.toList,toExpr out])

elab "infer_remotes " ds:term " using " enc:term : term => do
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
    mkListLit (mkConst ``RemotePlan) rows.toList

end RemotePlan
end FormalEVM.IR.Auto
