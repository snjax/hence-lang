import FormalEVM.DSL.Fixed.Peer
import FormalEVM.EVM.Keccak
import FormalEVM.IR.Auto.InferUpdates
import Lean.Elab.Tactic.ElabTerm

/-! Candidate plans for Fixed endpoints reading external words. This is
an untrusted producer. In particular, a plan says nothing about which value
the external contract returns or whether the read succeeds. -/
namespace FormalEVM.IR.Auto

/-- Each reply and checked arithmetic operation allocates one temporary,
starting at temp 0 for the first reply. Guards consume no indices. -/
structure ReadStep where
  target : Nat
  tag : Nat
  args : List String
  before : List Update.Test
  deriving Repr, DecidableEq

/-- Checks before the first request and after the last. Intermediate
checks and calculations live on the next request in `following`. -/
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
  following : List ReadStep := []
  deriving Repr, DecidableEq

/-- A mutable endpoint with embedded reads is lowered as one ordered sequence. -/
def Inference.hasSend (d : Lean.Expr) : Bool :=
  (d.find? fun e => e.isConstOf ``DSL.Fixed.transfer || e.isConstOf ``DSL.Fixed.transferFrom ||
    e.isConstOf ``DSL.Fixed.send).isSome

namespace RemotePlan
open DSL.Fixed Lean Meta Elab Inference

def inputs (p : RemotePlan) := p.types.length

private def stepJson (c : ReadStep) : Json :=
  Json.mkObj [
    ("target", toJson c.target), ("tag", toJson c.tag), ("args", toJson c.args),
    ("before", toJson (c.before.map Update.Test.json))]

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
                 ("result", k.result.json)]) ++
    (if p.following.isEmpty then [] else [("following", toJson (p.following.map stepJson))])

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
    (temps : Array Expr) (wanted : Atom) (a : Expr) : MetaM String := do
  if wanted == .address then
    if ← isDefEq a (mkApp (mkConst ``Context.self) ctx) then return "self"
    if ← isDefEq a (mkApp (mkConst ``Context.sender) ctx) then return "sender"
  if wanted == .uint then
    for x in temps, i in [:temps.size] do
      if ← isDefEq a x then return "temp" ++ toString i
  for (param,ty) in inputs, i in [:inputs.size] do
    if ← isDefEq a param then
      unless wanted == ty do throwError "readWord expects {wanted.abi}, input {i} is {ty.abi}"
      return "arg" ++ toString i
  throwError "expected a matching ABI input, address context field or uint256 temporary for readWord, got {a}"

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

private structure Call where
  target : Nat
  tag : Expr
  args : List String
  header : Expr
  address : Expr
  before : List Update.Test

private def lowerRead (ctx : Expr) (params : Array (Expr × Atom)) (slots temps : Array Expr)
    (call : Expr) (before : List Update.Test) : MetaM Call := do
  unless call.isAppOfArity ``readWord 4 do throwError "expected a direct readWord call"
  let target ← position slots call.appFn!.appFn!.appFn!.appArg!
  let values ← elements call.appFn!.appArg!
  let types ← (← elements call.appArg!).mapM kind
  unless types.size == values.size do throwError "readWord argument count differs from ABI"
  let args ← (types.zip values).mapM fun (wanted,a) => argument ctx params temps wanted a
  let header ← requestHeader call.appFn!.appFn!.appArg! types
  let tag ← mkAppM ``EVM.methodID #[← mkAppM ``Header.canonical #[header]]
  return ⟨target,tag,args.toList,header,slots[target]!,before⟩

/-- Lower each continuation under fresh symbols for all preceding replies
and checked intermediate values. A terminal read has no explicit bind. -/
private partial def viewRead (ctx : Expr) (params : Array (Expr × Atom)) (slots : Array Expr)
    (term : Expr) (temps : Array Expr := #[]) (calls : Array Call := #[]) :
    MetaM (List Call × Option ReadContinuation) :=
  let args := params.map Prod.fst
  Update.withTemps ctx args slots temps term fun values tests body => do
    if calls.isEmpty && !values.isEmpty then throwError "only guards are supported before readWord"
    if body.isAppOf ``Bind.bind then
      let call ← lowerRead ctx params slots values body.appFn!.appArg!.consumeMData tests.toList
      return ← withLocalDeclD `reply (mkConst ``Nat) fun x =>
        viewRead ctx params slots (mkApp body.appArg! x) (values.push x) (calls.push call)
    if body.isAppOfArity ``readWord 4 then
      let call ← lowerRead ctx params slots values body tests.toList
      if calls.isEmpty && tests.isEmpty then return ([call], none)
      let first := calls[0]?.getD call
      return ((calls.push call).toList, some ⟨first.before, [], .temp values.size⟩)
    let some first := calls[0]? | throwError "expected a readWord binding"
    -- Lean elides the final bind in `let n ← checked (...); return n`.
    if body.isAppOf ``liftM then
      let last ← Update.calculation ctx args slots values body.appArg!.consumeMData
      return (calls.toList, some ⟨first.before, (tests.push last).toList, .temp values.size⟩)
    unless body.isAppOf ``Pure.pure || body.isAppOf ``Flow.done do
      throwError "expected a uint256 result after readWord and checked operations"
    let #[result] ← Update.sources ctx args slots values #[body.appArg!] | unreachable!
    return (calls.toList, some ⟨first.before, tests.toList, result⟩)

private structure Inferred where
  plan : Expr
  headers : List Expr
  addresses : List Expr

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
    let vars := params.zip inputs
    let (calls, continuation) ← if isView then viewRead ctx vars slots body
      else do
        let call ← lowerRead ctx vars slots #[] body.appFn!.appArg!.consumeMData []
        pure ([call], none)
    let first :: following := calls | throwError "expected an external read"
    let more ← following.mapM fun c => mkAppM ``ReadStep.mk #[toExpr c.target,c.tag,toExpr c.args,toExpr c.before]
    let tail ← mkListLit (mkConst ``ReadStep) more
    let out ← if isView then pure none else some <$> destination slots encode body.appArg!
    let name ← mkAppM ``Header.name #[← mkAppM ``Endpoint.header #[d]]
    let plan ← mkAppM ``RemotePlan.mk #[name,toExpr first.target,first.tag,toExpr first.args,toExpr out,
      toExpr (inputs.toList.map Atom.abi),toExpr continuation,tail]
    return some ⟨plan,calls.map (·.header),calls.map (·.address)⟩

/-- Plans group requests by endpoint. Targets and interfaces retain every
request in source order, including repeated signatures or targets.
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
  infer ds enc fun _ rows => mkListLit (mkConst ``Header) (rows.flatMap (·.headers))

elab "infer_read_groups " ds:term " using " enc:term : term =>
  infer ds enc fun _ rows => do
    let ty ← mkAppM ``List #[mkConst ``Header]
    let groups ← rows.mapM fun row => mkListLit (mkConst ``Header) row.headers
    mkListLit ty groups

elab "infer_targets " ds:term " using " enc:term " at " s:term : term => do
  let fn ← infer ds enc fun state rows => do
    mkLambdaFVars #[state] (← mkListLit (mkConst ``Nat) (rows.flatMap (·.addresses)))
  let actual ← Term.elabTermEnsuringType s fn.bindingDomain!
  return (mkApp fn actual).headBeta

end RemotePlan
end FormalEVM.IR.Auto
