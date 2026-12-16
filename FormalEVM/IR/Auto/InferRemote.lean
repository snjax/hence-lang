import FormalEVM.DSL.Fixed.Peer
import FormalEVM.EVM.Keccak
import FormalEVM.IR.Auto.InferUpdates
import Lean.Elab.Tactic.ElabTerm

/-! Candidate plans for Fixed endpoints reading one external word. This is
an untrusted producer. In particular, a plan says nothing about which value
the external contract returns or whether the read succeeds. -/
namespace FormalEVM.IR.Auto

/-- The reply occupies temp 0. Only post-call arithmetic allocates further
temporaries, in evaluation order. Guards never consume a temporary index. -/
structure ReadContinuation where
  before : List Update.Test
  after : List Update.Test
  result : Update.Source
  deriving Repr, Lean.ToExpr, DecidableEq

structure RemotePlan where
  name : String
  target : Nat
  tag : Nat
  args : List String
  output : Option Nat
  types : List String := []
  continuation : Option ReadContinuation := none
  deriving Repr, DecidableEq

/-- A mutable endpoint with embedded reads is lowered as one ordered sequence. -/
def Inference.hasSend (d : Lean.Expr) : Bool :=
  (d.find? fun e => e.isConstOf ``DSL.Fixed.transfer || e.isConstOf ``DSL.Fixed.transferFrom ||
    e.isConstOf ``DSL.Fixed.send).isSome

namespace RemotePlan
open DSL.Fixed Lean Meta Elab Inference

def inputs (p : RemotePlan) := p.types.length

def json (p : RemotePlan) : Json :=
  Json.mkObj <| [
    ("name", toJson p.name), ("target", toJson p.target), ("tag", toJson p.tag),
    ("args", toJson p.args), ("output", toJson p.output)] ++
    (if p.inputs == 0 then [] else [("inputs", toJson p.inputs)]) ++
    (if p.types.contains "uint256" then [("types", toJson p.types)] else []) ++
    (match p.continuation with
    | none => []
    | some k => [("before", toJson (k.before.map Update.Test.json)),
                 ("after", toJson (k.after.map Update.Test.json)),
                 ("result", k.result.json)])

def exportPlans (plans : List RemotePlan) : IO Unit := do
  IO.println (toJson (plans.map json)).compress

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

private def kind (field : Expr) : MetaM Atom := do
  let ty ← whnf field
  if ty.isAppOf ``Field.scalar then
    let atom ← whnf ty.appArg!
    if atom.isConstOf ``Atom.uint then return .uint
    if atom.isConstOf ``Atom.address then return .address
  throwError "expected a uint256 or address field for readWord, got {field}"

/-- Nat alone cannot distinguish an address from a full ABI word. Match
each source against the declared external field, even under reordering. -/
private def argument (ctx : Expr) (inputs : Array (Expr × Atom))
    (wanted : Atom) (a : Expr) : MetaM String := do
  if wanted == .address then
    if ← isDefEq a (mkApp (mkConst ``Context.self) ctx) then return "self"
    if ← isDefEq a (mkApp (mkConst ``Context.sender) ctx) then return "sender"
  for (param,ty) in inputs, i in [:inputs.size] do
    if ← isDefEq a param then
      unless wanted == ty do throwError "readWord expects {wanted.abi}, input {i} is {ty.abi}"
      return "arg" ++ toString i
  throwError "expected an ABI input or address context field for readWord, got {a}"

/-- Keep only the closed header. In legacy calls the default field list
maps over symbolic arguments, so normalize each field separately. -/
def requestHeader (method : Expr) (types : Array Atom) : MetaM Expr := do
  let method ← whnf method
  if method.hasFVar then throwError "expected a static readWord method name"
  let fields ← types.mapM fun ty =>
    mkAppM ``Field.scalar #[mkConst (if ty == .uint then ``Atom.uint else ``Atom.address)]
  let args := List.replicate types.size (0 : Nat)
  let fs ← mkListLit (mkConst ``Field) fields.toList
  let call ← whnf (← mkAppM ``readWord #[mkNatLit 0,method,toExpr args,fs])
  unless call.isAppOf ``Flow.call do throwError "expected a readWord request"
  whnf (← mkAppM ``Request.method #[call.appFn!.appArg!])

/-- Lower one read and its view continuation over a fresh, arbitrary answer.
Keep the direct read plan unchanged, including its JSON representation. -/
private def viewRead (ctx : Expr) (args slots : Array Expr) (term : Expr) :
    MetaM (Expr × Option ReadContinuation) :=
  Update.withPrefix ctx args slots term fun temps before body => do
    unless temps.isEmpty do throwError "only guards are supported before readWord"
    if body.isAppOfArity ``readWord 4 then
      return (body, if before.isEmpty then none else some ⟨before.toList, [], .temp 0⟩)
    unless body.isAppOf ``Bind.bind do throwError "expected a readWord binding"
    let call := body.appFn!.appArg!.consumeMData
    unless call.isAppOfArity ``readWord 4 do throwError "expected a single readWord call"
    withLocalDeclD `reply (mkConst ``Nat) fun reply =>
      Update.withTemps ctx args slots #[reply] (mkApp body.appArg! reply) fun values after tail => do
        -- Lean elides the final bind in `let n ← checked (...); return n`.
        -- Capture its operation even when closed operands would reduce.
        if tail.isAppOf ``liftM then
          let last ← Update.calculation ctx args slots values tail.appArg!.consumeMData
          return (call, some ⟨before.toList, (after.push last).toList, .temp values.size⟩)
        unless tail.isAppOf ``Pure.pure || tail.isAppOf ``Flow.done do
          throwError "expected a uint256 result after readWord and checked operations"
        let #[result] ← Update.sources ctx args slots values #[tail.appArg!] | unreachable!
        return (call, some ⟨before.toList, after.toList, result⟩)

private structure Inferred where
  plan : Expr
  header : Expr
  address : Expr

private def infer? (state ctx encode : Expr) (slots : Array Expr) (d : Expr) :
    MetaM (Option Inferred) := do
  let d := d.consumeMData
  if hasSend d then return none
  unless (d.find? (·.isConstOf ``readWord)).isSome do return none
  let isView := d.isAppOfArity ``query 5
  unless isView || d.isAppOfArity ``action 4 do throwError "expected a Fixed endpoint"
  let fields := if isView then d.appFn!.appFn!.appArg! else d.appFn!.appArg!
  let inputs ← (← elements fields).mapM kind
  if isView && !(← whnf d.appFn!.appArg!).isConstOf ``Atom.uint then
    throwError "expected a uint256 view returning the readWord result"
  let decls := inputs.map fun _ => (`arg,fun _ => pure (mkConst ``Nat))
  withLocalDeclsD decls fun params => do
    let term := mkAppN d.appArg! (#[state,ctx] ++ params)
    let body := (← zetaReduce term.headBeta).headBeta.consumeMData
    unless isView || body.isAppOf ``Bind.bind do throwError "expected a readWord binding"
    let (call, continuation) ← if isView then viewRead ctx params slots body
      else pure (body.appFn!.appArg!.consumeMData, none)
    unless call.isAppOfArity ``readWord 4 do throwError "expected a direct readWord call"
    let target ← position slots call.appFn!.appFn!.appFn!.appArg!
    let values ← elements call.appFn!.appArg!
    let types ← (← elements call.appArg!).mapM kind
    unless types.size == values.size do throwError "readWord argument count differs from ABI"
    let args ← (types.zip values).mapM fun (wanted,a) => argument ctx (params.zip inputs) wanted a
    let header ← requestHeader call.appFn!.appFn!.appArg! types
    let tag ← mkAppM ``EVM.methodID #[← mkAppM ``Header.canonical #[header]]
    let out ← if isView then pure none else some <$> destination slots encode body.appArg!
    let name ← mkAppM ``Header.name #[← mkAppM ``Endpoint.header #[d]]
    let plan ← mkAppM ``RemotePlan.mk #[name,toExpr target,tag,toExpr args.toList,toExpr out,
      toExpr (inputs.toList.map Atom.abi),toExpr continuation]
    return some ⟨plan,header,slots[target]!⟩

/-- All projections retain one entry per remote endpoint in source order.
Address expressions are identified on a fresh state before any concrete
values are substituted, even when several fields have the same value. -/
private def infer (ds enc : Term) (project : Expr → List Inferred → MetaM Expr) :
    Term.TermElabM Expr := do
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
    project state rows.toList

elab "infer_remotes " ds:term " using " enc:term : term =>
  infer ds enc fun _ rows => mkListLit (mkConst ``RemotePlan) (rows.map (·.plan))

elab "infer_interfaces " ds:term " using " enc:term : term =>
  infer ds enc fun _ rows => mkListLit (mkConst ``Header) (rows.map (·.header))

elab "infer_targets " ds:term " using " enc:term " at " s:term : term => do
  let fn ← infer ds enc fun state rows => do
    mkLambdaFVars #[state] (← mkListLit (mkConst ``Nat) (rows.map (·.address)))
  let actual ← Term.elabTermEnsuringType s fn.bindingDomain!
  return (mkApp fn actual).headBeta

end RemotePlan
end FormalEVM.IR.Auto
