import FormalEVM.IR.Auto.InferUpdates

/-! Untrusted lowering for pure Fixed views that call named Option kernels.
Only the kernel interface is supplied to the producer. Index bounds, field
order, immediate flags and admissible early failures come from the source.
As with other candidates, each linked path needs independent Query replay. -/
namespace FormalEVM.IR.Auto.PureQuery
open DSL.Fixed Lean Meta Elab Inference

structure Call where
  head : String
  flag : Option Bool
  args : List Update.Source
  deriving Repr, ToExpr

instance : Lean.ToJson Call where
  toJson c := Json.mkObj [("head", toJson c.head), ("flag", toJson c.flag),
    ("args", toJson (c.args.map Update.Source.json))]

structure Plan where
  name : String
  inputs : List String
  bounds : List (Nat × Nat)
  different : List (Nat × Nat)
  shifts : List (Nat × Nat)
  prepare : Option Call
  target : Call
  deriving Repr, Lean.ToJson

structure Scope where
  slots : Array Expr
  ctx : Expr
  heads : Array Name
  accepts : Bool → Name → Bool := fun _ _ => true
  params : Array Expr
  -- Fresh Nat symbols for raw unsigned parameters and converted signed indices.
  args : Array (Nat × Expr)
  bounds : List (Nat × Nat) := []
  prepare : Option (Expr × Call) := none
  temps : Array Expr := #[]

private def Scope.input? (s : Scope) (e : Expr) :=
  (s.args.find? fun (_,x) => x == e.consumeMData).map Prod.fst

def Scope.word (s : Scope) (operand : Expr) : MetaM Update.Source := do
  let temps := s.temps ++ (s.prepare.map Prod.fst).toArray
  let vs ← Update.sources s.ctx (s.args.map Prod.snd) s.slots temps #[operand]
  -- Unsigned parameters are available immediately, signed ones only after
  -- index. Restore original calldata order independent of binding order.
  let some value := vs[0]? | throwError "missing word source"
  match value with
  | .arg i => return .arg s.args[i]!.1
  | v => return v

private def Scope.words (s : Scope) (operand : Expr) : MetaM (Array Update.Source) := do
  let ty ← whnf (← inferType operand)
  if ty.isConstOf ``Nat then return #[← s.word operand]
  let some name := ty.getAppFn.constName? | throwError "expected a fixed word product"
  let env ← getEnv
  unless isStructure env name do throwError "expected a fixed word product, got {ty}"
  let mut fields := #[]
  for field in getStructureFields env name do
    let part ← mkProjection operand field
    unless ← isDefEq (← inferType part) (mkConst ``Nat) do
      throwError "kernel products must contain only words"
    fields := fields.push (← s.word part)
  return fields

def expose (term : Expr) (stop : Expr → Bool) : MetaM Expr := do
  let mut e := term
  for _ in [:32] do
    e := (← zetaReduce e.headBeta).headBeta.consumeMData
    if stop e then return e
    if let some reduced ← reduceRecMatcher? e then
      e := reduced
      continue
    let some body ← unfoldDefinition? e | break
    e := body
  throwError "expected a kernel call or a pure binding, got {term}"

def Scope.call (s : Scope) (e : Expr) : MetaM Call := do
  unless ← isDefEq (← inferType e) (mkApp (mkConst ``Option [.zero]) (mkConst ``Nat)) do
    throwError "expected a word-valued Option kernel"
  let mut flag := none
  let mut args := #[]
  for x in e.getAppArgs do
    if ← isDefEq (← inferType x) (mkConst ``Bool) then
      let v ← whnf x
      unless flag.isNone && (v.isConstOf ``Bool.false || v.isConstOf ``Bool.true) do
        throwError "expected a single static kernel flag"
      flag := some (v.isConstOf ``Bool.true)
    else
      args := args ++ (← s.words x)
  return ⟨e.getAppFn.constName!.toString,flag,args.toList⟩

private structure Facts where
  different : List (Nat × Nat) := []
  shifts : List (Nat × Nat) := []

private partial def Scope.ne (s : Scope) (p : Expr) : List (Nat × Nat) :=
  let p := p.consumeMData
  if p.isAppOf ``And then s.ne p.appFn!.appArg! ++ s.ne p.appArg!
  else if p.isAppOf ``Ne then
    match s.input? p.appFn!.appArg!, s.input? p.appArg! with
    | some i, some j => [(i,j)]
    | _,_ => []
  else []

/-- For small bounded indices, a closed factor can be minimized exactly.
Failure to infer a bound just omits the optional early overflow check. -/
private def Scope.factor (s : Scope) (term : Expr) : MetaM (Option Nat) := do
  if !term.hasFVar then return ← getNatValue? (← whnf term)
  for (i,x) in s.args do
    if !term.containsFVar x.fvarId! then continue
    let some n := s.bounds.lookup i | return none
    if n > 256 then return none
    let mut m := 2^256
    for j in [:n] do
      let f := term.replaceFVar x (mkNatLit j)
      if f.hasFVar then return none
      let some v ← getNatValue? (← whnf f) | return none
      m := min m v
    return some m
  return none

/-- Visit only mandatory computations under Option.bind. An unknown
branch, opaque helper or exhausted budget yields no additional checks. -/
private partial def Scope.scan (s : Scope) (term : Expr) (depth : Nat := 16) : MetaM Facts := do
  if depth == 0 then return {}
  let e := (← zetaReduce term.headBeta).headBeta.consumeMData
  unless s.args.any (fun (_,x) => e.containsFVar x.fvarId!) do return {}
  if e.isAppOf ``Bind.bind then
    unless (← whnf (← inferType e)).isAppOf ``Option do return {}
    let first ← s.scan e.appFn!.appArg! (depth-1)
    let k := e.appArg!
    let ty ← whnf (← inferType k)
    let rest ← withLocalDeclD `answer ty.bindingDomain! fun x =>
      s.scan (mkApp k x) (depth-1)
    return ⟨first.different ++ rest.different, first.shifts ++ rest.shifts⟩
  if e.isAppOf ``guard then return {different := s.ne e.appFn!.appArg!}
  if e.isAppOf ``DSL.Checked.mul then
    let a := e.appFn!.appArg!
    let b := e.appArg!
    for (v,f) in [(a,b),(b,a)] do
      if let some i := s.input? v then
        if let some m ← s.factor f then
          if m ≥ 2 then return {shifts := [(i,256 - m.log2)]}
    return {}
  if e.isAppOf ``ite then
    let dec := e.appFn!.appFn!.appArg!
    if dec.hasFVar then return {}
    let v ← whnf (← mkDecide e.appFn!.appFn!.appFn!.appArg!)
    if v.isConstOf ``Bool.true then return ← s.scan e.appFn!.appArg! (depth-1)
    if v.isConstOf ``Bool.false then return ← s.scan e.appArg! (depth-1)
    return {}
  if let some body ← unfoldDefinition? e then return ← s.scan body (depth-1)
  return {}

private partial def Scope.infer (s : Scope) (name : Expr) (inputs : List String) (term : Expr) :
    MetaM Expr := do
  let e ← expose term fun v => v.isAppOf ``Bind.bind || v.isAppOf ``liftM
  let more := e.isAppOf ``Bind.bind
  let step := if more then e.appFn!.appArg!.consumeMData else e
  unless step.isAppOf ``liftM do throwError "expected an Option computation"
  let op ← expose step.appArg! fun v => v.isAppOf ``index || s.heads.contains (v.getAppFn.constName?.getD .anonymous)
  if op.isAppOf ``index then
    unless more do throwError "expected a kernel after index"
    let some pos := s.params.idxOf? op.appFn!.appArg!.consumeMData
      | throwError "expected an ABI index argument"
    let some limit ← getNatValue? (← whnf op.appArg!) | throwError "expected a static index bound"
    unless 0 < limit && limit ≤ 2^127 && (s.bounds.lookup pos).isNone do
      throwError "invalid or repeated signed index bound"
    return ← withLocalDeclD `index (mkConst ``Nat) fun x =>
      Scope.infer {s with args := s.args.push (pos,x), bounds := s.bounds ++ [(pos,limit)]}
        name inputs (mkApp e.appArg! x)
  unless s.accepts more op.getAppFn.constName! do throwError "unexpected kernel role"
  let call ← s.call op
  if more then
    unless s.prepare.isNone do throwError "expected one preparatory kernel"
    return ← withLocalDeclD `prepared (mkConst ``Nat) fun x =>
      Scope.infer {s with prepare := some (x,call)} name inputs (mkApp e.appArg! x)
  unless s.params.size == s.args.size do throwError "every signed input must be checked by index"
  unless call.args.count (.temp 0) == s.prepare.toList.length do
    throwError "expected the preparatory result exactly once"
  let facts ← s.scan op
  mkAppM ``Plan.mk #[name,toExpr inputs,toExpr s.bounds,toExpr facts.different.eraseDups,
    toExpr facts.shifts.eraseDups,toExpr (s.prepare.map Prod.snd),toExpr call]

def withView (scope : Scope) (state d : Expr)
    (k : Scope → Expr → List String → Expr → MetaM Expr) : MetaM Expr := do
  let d := d.consumeMData
  unless d.isAppOfArity ``query 5 && (← whnf d.appFn!.appArg!).isConstOf ``Atom.uint do
    throwError "expected a Fixed uint256 query"
  let fields ← elements d.appFn!.appFn!.appArg!
  let mut types := #[]
  for f in fields do
    let field ← whnf f
    unless field.isAppOf ``Field.scalar do throwError "expected scalar query inputs"
    let kind ← whnf field.appArg!
    if kind.isConstOf ``Atom.int128 then types := types.push "int128"
    else if kind.isConstOf ``Atom.uint then types := types.push "uint256"
    else throwError "expected an index or a word"
  let name := d.appFn!.appFn!.appFn!.appArg!
  let decls := types.map fun t => (`arg, fun _ => pure (mkConst (if t == "int128" then ``Int else ``Nat)))
  withLocalDeclsD decls fun params => do
    let args := (Array.range types.size).filterMap fun i =>
      if types[i]! == "uint256" then some (i,params[i]!) else none
    let s := {scope with args,params}
    k s name types.toList (mkAppN d.appArg! (#[state,scope.ctx] ++ params))

def select (ds enc indices : Term) (heads : Array Name) (plan : Name)
    (k : Scope → Expr → List String → Expr → MetaM Expr) : Term.TermElabM Expr := do
  Update.withSelection ds enc (some indices) fun state ctx _ slots methods => do
    let s : Scope := {ctx, heads, slots, args := #[], params := #[]}
    let rows ← methods.mapM fun d => withView s state d k
    mkListLit (mkConst plan) rows.toList

elab "infer_queries " ds:term " selecting " indices:term " using " enc:term
    " kernels " "[" names:ident,* "]" : term => do
  let heads ← names.getElems.mapM fun name => realizeGlobalConstNoOverloadWithInfo name
  select ds enc indices heads ``Plan Scope.infer

/-- Keep each successful plan next to its ABI position. Replay uses the
same declaration order as the emitter, even after methods move. -/
structure Matches (α : Type) where
  entries : List (Nat × α)

def Matches.rows {α : Type} (m : Matches α) := m.entries.map Prod.fst
def Matches.plans {α : Type} (m : Matches α) := m.entries.map Prod.snd

/-- Try the same lowering used by explicit selection on each view. MetaM
keeps heartbeat exhaustion, recursion limits and interrupts fatal. A rows-only
probe may be empty. Asking for plans requires a compatible endpoint. -/
def discover (ds enc : Term) (heads : Array Name) (plan : Option Name)
    (lower : Scope → Expr → Expr → MetaM Expr) : Term.TermElabM Expr :=
  Update.withSelection ds enc none fun state ctx _ slots methods => do
    let s : Scope := {ctx, heads, slots, args := #[], params := #[]}
    let mut found := #[]
    for d in methods, i in [:methods.size] do
      unless d.consumeMData.isAppOfArity ``query 5 do continue
      if let some p ← observing? (lower s state d) then found := found.push (i,p)
    let some plan := plan | return toExpr (found.map Prod.fst).toList
    if found.isEmpty then throwError "no compatible query for {plan} with the supplied kernels"
    let pairs ← found.mapM fun (i,p) => mkAppM ``Prod.mk #[mkNatLit i,p]
    let pair ← mkAppM ``Prod #[mkConst ``Nat, mkConst plan]
    mkAppM ``Matches.mk #[← mkListLit pair pairs.toList]

-- A preparatory kernel can itself have a public endpoint serviced by
-- another plan. Test the role of the actual call after unfolding wrappers.
private def detect (ds enc : Term) (names helpers : Array Ident) (plan : Option Name) :
    Term.TermElabM Expr := do
  let targets ← names.mapM fun name => realizeGlobalConstNoOverloadWithInfo name
  let prepare ← helpers.mapM fun name => realizeGlobalConstNoOverloadWithInfo name
  let accepts := fun (more : Bool) head => (if more then prepare else targets).contains head
  discover ds enc (targets ++ prepare) plan fun s state d =>
    withView {s with accepts} state d Scope.infer

elab "infer_query_rows " ds:term " using " enc:term " kernels " "[" names:ident,* "]"
    " preparing " "[" helpers:ident,* "]" : term =>
  detect ds enc names.getElems helpers.getElems none

elab "infer_query_rows " ds:term " using " enc:term " kernels " "[" names:ident,* "]" : term =>
  detect ds enc names.getElems #[] none

elab "infer_queries " ds:term " using " enc:term " kernels " "[" names:ident,* "]"
    " preparing " "[" helpers:ident,* "]" : term =>
  detect ds enc names.getElems helpers.getElems (some ``Plan)

elab "infer_queries " ds:term " using " enc:term " kernels " "[" names:ident,* "]" : term =>
  detect ds enc names.getElems #[] (some ``Plan)

end FormalEVM.IR.Auto.PureQuery
