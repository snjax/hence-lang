import FormalEVM.IR.Auto.Inference
import FormalEVM.IR.Auto.ErrorABI
import FormalEVM.DSL.Checked
import Lean.Elab.Tactic.ElabTerm

/-! Untrusted lowering for local Fixed actions. Apply each source lambda to a
free state, context and arguments. Compare both encodings on these same symbols,
so declaration positions, field names and argument names need not match.
The independent lifter and replay_guarded check the linked bytes against the
original endpoints, not against these candidate plans. -/
namespace FormalEVM.IR.Auto.Update
open DSL.Fixed Lean Meta Elab Inference

inductive Source where
  | arg (index : Nat)
  | temp (index : Nat)
  | slot (index : Nat)
  | lit (value : Nat)
  | caller
  | time
  deriving Repr, ToExpr, DecidableEq

inductive Test where
  | guard (op : String) (lhs rhs : Source) (errorName : String) (values : List Source)
  | eq (lhs rhs : Source)
  | lt (lhs rhs : Source)
  | le (lhs rhs : Source)
  | add (lhs rhs : Source)
  | sub (lhs rhs : Source)
  | subFinite (lhs rhs : Source)
  | mul (lhs rhs : Source)
  | div (lhs rhs : Source)
  deriving Repr, ToExpr, DecidableEq

def Source.json : Source → Json
  | .temp i => toJson ("temp", i)
  | .arg i => toJson ("arg", i)
  | .slot k => toJson ("slot", k)
  | .lit n => toJson ("lit", n)
  | .caller => toJson ("caller", 0)
  | .time => toJson ("time", 0)

def Test.json : Test → Json
  | .guard op x y name vs => .arr #[.str op, x.json, y.json, .str name, toJson (vs.map Source.json)]
  | .add x y => .arr #[.str "add", x.json, y.json]
  | .sub x y => .arr #[.str "sub", x.json, y.json]
  | .subFinite x y => .arr #[.str "subFinite", x.json, y.json]
  | .mul x y => .arr #[.str "mul", x.json, y.json]
  | .div x y => .arr #[.str "div", x.json, y.json]
  | .eq x y => .arr #[.str "eq", x.json, y.json]
  | .lt x y => .arr #[.str "lt", x.json, y.json]
  | .le x y => .arr #[.str "le", x.json, y.json]

structure Emission where
  event : Event
  values : List Source
  deriving Repr

structure Plan where
  header : Header
  tests : List Test
  writes : List (Nat × Source)
  logs : List Emission
  deriving Repr

private structure Scope where
  ctx : Expr
  args : Array Expr
  slots : Array Expr
  temps : Array Expr

private def Scope.source (env : Scope) (e : Expr) : MetaM Source := do
  for x in env.temps, i in [:env.temps.size] do
    if ← isDefEq e x then return .temp i
  for arg in env.args, i in [:env.args.size] do
    if ← isDefEq e arg then return .arg i
  if ← isDefEq e (mkApp (mkConst ``Context.sender) env.ctx) then return .caller
  if ← isDefEq e (mkApp (mkConst ``Context.time) env.ctx) then return .time
  if let some n ← getNatValue? (← whnf e) then
    unless n < 2^256 do throwError "update literal exceeds one word"
    return .lit n
  let mut found := none
  for slot in env.slots, i in [:env.slots.size] do
    if ← isDefEq slot e then
      if found.isSome then throwError "ambiguous storage source {e}"
      found := some i
  let some k := found | throwError "unsupported update source {e}"
  return .slot k

private partial def Scope.conditions (env : Scope) (p : Expr) : MetaM (List Test) := do
  let p := p.consumeMData
  if p.isAppOf ``And then
    return (← env.conditions p.appFn!.appArg!) ++ (← env.conditions p.appArg!)
  let op ← if p.isAppOf ``Eq then pure Test.eq
           else if p.isAppOf ``LT.lt then pure Test.lt
           else if p.isAppOf ``LE.le || p.isAppOf ``GE.ge then pure Test.le
           else throwError "unsupported update requirement {p}"
  let x := p.appFn!.appArg!
  unless ← isDefEq (← inferType x) (mkConst ``Nat) do
    throwError "expected a Nat comparison, got {p}"
  if p.isAppOf ``GE.ge then return [op (← env.source p.appArg!) (← env.source x)]
  return [op (← env.source x) (← env.source p.appArg!)]

/-- Bind checked intermediate values to fresh symbols, preserving source order.
A continuation can consume these same values after one or more calls. -/
private def Scope.calculation (env : Scope) (op : Expr) : MetaM Test := do
  let step ← if op.isAppOfArity ``DSL.Checked.add 2 then pure Test.add
             else if op.isAppOfArity ``DSL.Checked.sub 2 then pure Test.sub
             else if op.isAppOfArity ``DSL.Checked.mul 2 then pure Test.mul
             else if op.isAppOfArity ``DSL.Checked.div 2 then pure Test.div
             else throwError "expected checked arithmetic, got {op}"
  return step (← env.source op.appFn!.appArg!) (← env.source op.appArg!)

private partial def Scope.prefix {α : Type} (env : Scope) (term : Expr)
    (tests : Array Test) (k : Array Expr → Array Test → Expr → MetaM α)
    (stop : Expr → MetaM Bool := fun _ => pure false) : MetaM α := do
  let body := (← zetaReduce term.headBeta).headBeta.consumeMData
  if body.isAppOf ``Bind.bind then
    let guard := body.appFn!.appArg!.consumeMData
    if guard.isAppOf ``liftM then
      if ← stop guard.appArg! then return ← k env.temps tests body
      let test ← env.calculation guard.appArg!.consumeMData
      return ← withLocalDeclD `tmp (mkConst ``Nat) fun x =>
        Scope.prefix {env with temps := env.temps.push x} (mkApp body.appArg! x)
          (tests.push test) k stop
    if guard.isAppOfArity ``DSL.Fixed.requireOr 4 then
      let #[p,_,decl,values] := guard.getAppArgs | throwError "invalid typed guard"
      let .lit (.strVal name) ← whnf (← mkAppM ``ErrorDecl.name #[decl])
        | throwError "expected a static ABI error name"
      let operands ← (← elements values).mapM env.source
      let mut tagged := tests
      for test in ← env.conditions p do
        let (op,x,y) ← match test with
          | .eq x y => pure ("eq",x,y)
          | .lt x y => pure ("lt",x,y)
          | .le x y => pure ("le",x,y)
          | _ => throwError "expected a predicate in a typed guard"
        tagged := tagged.push (.guard op x y name operands.toList)
      return ← env.prefix (mkApp body.appArg! (mkConst ``Unit.unit)) tagged k stop
    if guard.isAppOf ``DSL.Fixed.require then
      return ← env.prefix (mkApp body.appArg! (mkConst ``Unit.unit))
        (tests ++ (← env.conditions guard.appFn!.appArg!).toArray) k stop
  k env.temps tests body

def sources (ctx : Expr) (args slots temps operands : Array Expr) : MetaM (Array Source) :=
  operands.mapM (Scope.source ⟨ctx,args,slots,temps⟩)

def calculation (ctx : Expr) (args slots temps : Array Expr) (op : Expr) : MetaM Test :=
  Scope.calculation ⟨ctx,args,slots,temps⟩ op

def comparisons (ctx : Expr) (args slots temps : Array Expr) (p : Expr) : MetaM (List Test) :=
  Scope.conditions ⟨ctx,args,slots,temps⟩ p

/-- Continue lowering local checks after external replies. The additional
symbols are already on the stack and precede results from these checks. -/
def withTemps {α : Type} (ctx : Expr) (args slots temps : Array Expr) (term : Expr)
    (k : Array Expr → Array Test → Expr → MetaM α)
    (stop : Expr → MetaM Bool := fun _ => pure false) : MetaM α :=
  Scope.prefix ⟨ctx,args,slots,temps⟩ term #[] k stop

def withPrefix {α : Type} (ctx : Expr) (args slots : Array Expr) (term : Expr)
    (k : Array Expr → Array Test → Expr → MetaM α) : MetaM α :=
  withTemps ctx args slots #[] term k

/-- Bind event arguments to the same symbols as the transition. A backend
without storage snapshots can omit slots and temps to reject such operands. -/
def emissions (ctx : Expr) (args : Array Expr) (r : Expr)
    (slots : Array Expr := #[]) (temps : Array Expr := #[]) : MetaM Expr := do
  let env : Scope := ⟨ctx,args,slots,temps⟩
  let mut logs := #[]
  for l in (← elements (← mkAppM ``Result.logs #[r])) do
    let event ← mkAppM ``DSL.Fixed.Log.event #[l]
    let values ← elements (← mkAppM ``DSL.Fixed.Log.values #[l])
    let fields ← values.mapM env.source
    let event ← whnf event
    if event.hasFVar then throwError "expected a static event signature"
    logs := logs.push (← mkAppM ``Emission.mk #[event,toExpr fields.toList])
  mkListLit (mkConst ``Emission) logs.toList

private def Scope.finish (env : Scope) (encode d body : Expr) (tests : Array Test)
    (allowEmpty : Bool) : MetaM Expr := do
  let result ← whnf body
  unless result.isAppOf ``Flow.done do
    throwError "expected an unconditional local result after checks, got {body}"
  let r := result.appArg!
  unless (← elements (← mkAppM ``Result.values #[r])).isEmpty do
    throwError "unexpected return values in a Fixed action"
  let post ← elements (mkApp encode (← mkAppM ``Result.state #[r]))
  unless post.size == env.slots.size do throwError "state-dependent storage width"
  let mut writes := #[]
  for old in env.slots, new in post, i in [:post.size] do
    unless ← isDefEq old new do writes := writes.push (i, ← env.source new)
  if writes.isEmpty && !allowEmpty then throwError "no encoded state change in local update"
  let events ← emissions env.ctx env.args r env.slots env.temps
  let header ← mkAppM ``Endpoint.header #[d]
  mkAppM ``Plan.mk #[header,toExpr tests.toList,toExpr writes.toList,events]

/-- Lower the continuation of an acknowledged call using the same rules,
symbols and simultaneous writes as a standalone local action. -/
def lowerContinuation (ctx encode d term : Expr) (args slots : Array Expr)
    (temps : Array Expr := #[]) (allowEmpty := false) : MetaM Expr :=
  let env : Scope := ⟨ctx,args,slots,temps⟩
  env.prefix term #[] fun values tests body =>
    Scope.finish {env with temps := values} encode d body tests allowEmpty

private def inferUpdate (state ctx encode d : Expr) (slots : Array Expr)
    (withReplies := false) : MetaM Expr := do
  let d := d.consumeMData
  unless d.isAppOfArity ``action 4 || (withReplies && d.isAppOfArity ``ackAction 4) do
    throwError "expected a Fixed action, got {d}"
  let fields ← elements d.appFn!.appArg!
  for field in fields do
    let ty ← whnf field
    unless ty.isAppOf ``Field.scalar && ((← whnf ty.appArg!).isConstOf ``Atom.uint ||
        (← whnf ty.appArg!).isConstOf ``Atom.address) do
      throwError "expected a uint256 or address input, got {field}"
  let decls := fields.map fun _ => (`arg,fun _ => pure (mkConst ``Nat))
  withLocalDeclsD decls fun args =>
    lowerContinuation ctx encode d (mkAppN d.appArg! (#[state,ctx] ++ args)) args slots

def withSelection (ds encoder : Term) (ks : Option Term)
    (k : Expr → Expr → Expr → Array Expr → Array Expr → MetaM Expr) : Term.TermElabM Expr := do
  let encode ← Term.elabTerm encoder none
  let ty ← whnf (← inferType encode)
  unless ty.isForall do throwError "expected a storage encoder"
  let σ := ty.bindingDomain!
  let methods ← Term.elabTermEnsuringType ds (mkApp (mkConst ``List [.zero]) (mkApp (mkConst ``Endpoint) σ))
  Term.synthesizeSyntheticMVarsNoPostponing
  let mut methods ← elements (← instantiateMVars methods)
  if let some ks := ks then
    let ks ← Term.elabTermEnsuringType ks (mkApp (mkConst ``List [.zero]) (mkConst ``Nat))
    Term.synthesizeSyntheticMVarsNoPostponing
    let mut selected := #[]
    for k in (← elements (← instantiateMVars ks)) do
      let some i ← getNatValue? (← whnf k) | throwError "expected a static method index"
      let some d := methods[i]? | throwError "missing action at index {i}"
      selected := selected.push d
    methods := selected
  withLocalDeclD `state σ fun state => withLocalDeclD `ctx (mkConst ``DSL.Fixed.Context) fun ctx => do
    let slots ← elements (mkApp encode state)
    k state ctx encode slots methods

-- A candidate that needs an intermediate arithmetic word always uses
-- guarded replay, whether or not it also emits a log.
inductive Replay where
  | write | event | guarded
  deriving DecidableEq, BEq, Repr

def Plan.replay (p : Plan) : Replay :=
  if p.tests.any (fun t => match t with
    | .add .. | .sub .. | .mul .. | .div .. => true
    | _ => false) then .guarded
  else if p.logs.isEmpty then .write else .event

structure LocalRows where
  entries : List (Nat × Plan)

def LocalRows.indices (rows : LocalRows) (kind : Replay) : List Nat :=
  rows.entries.filterMap fun (i,p) => if p.replay == kind then some i else none

def LocalRows.plans (rows : LocalRows) : List Plan := rows.entries.map Prod.snd

/-- Probe each endpoint with the strict update compiler. An unsupported
action remains available to other compilers. Coverage still requires a
certificate for every original endpoint, including all skipped candidates. -/
elab "infer_local_rows " ds:term " using " enc:term : term =>
  withSelection ds enc none fun state ctx encode slots methods => do
    let mut pairs := #[]
    for d in methods, i in [:methods.size] do
      if !d.consumeMData.isAppOfArity ``action 4 then continue
      if let some p ← observing? (inferUpdate state ctx encode d slots) then
        pairs := pairs.push (← mkAppM ``Prod.mk #[mkNatLit i,p])
    let pair ← mkAppM ``Prod #[mkConst ``Nat, mkConst ``Plan]
    mkAppM ``LocalRows.mk #[← mkListLit pair pairs.toList]

private def elaborateUpdates (ds encoder : Term) (ks : Option Term)
    (withReplies := false) : Term.TermElabM Expr :=
  withSelection ds encoder ks fun state ctx encode slots methods => do
    let rows ← methods.mapM fun d => inferUpdate state ctx encode d slots withReplies
    mkListLit (mkConst ``Plan) rows.toList

elab "infer_updates " ds:term " using " enc:term : term =>
  elaborateUpdates ds enc none
elab "infer_updates " ds:term " selecting " ks:term " using " enc:term : term =>
  elaborateUpdates ds enc (some ks)

/-- In profiles with header replay, the action lambda describes the writes
    and the original endpoint header selects the success reply. -/
elab "infer_header_updates " ds:term " using " enc:term : term =>
  elaborateUpdates ds enc none true

end FormalEVM.IR.Auto.Update
