import Hence.IR.Auto.InferCalls
import Hence.IR.Auto.InferUpdates

/-! Untrusted hints for Fixed multi-asset payouts. Flatten nested Flow and
Option binds over symbolic calldata, state and fresh results. The consumer
can fuse adjacent steps, but the linked bytes still need Sequence replay. -/
namespace Hence.IR.Auto.Payout
open DSL.Fixed Lean Meta Elab Inference Update

-- Untrusted producers can ask for the only matching action in an API.
-- The returned index feeds the independent coverage and replay checks.
structure Located (α : Type) where
  index : Nat
  plan : α

def Located.rows {α : Type} (r : Located α) := [r.index]

abbrev Lower := Expr → Expr → Expr → Expr → Array Expr → MetaM Expr

private def discover (ds enc : Term) (lower : Lower)
    (accept : Array (Nat × Expr) → MetaM Expr) : Term.TermElabM Expr :=
  withSelection ds enc none fun state ctx encode slots methods => do
    let mut found := #[]
    for d in methods, i in [:methods.size] do
      if !d.consumeMData.isAppOfArity ``action 4 then continue
      if let some p ← observing? (lower state ctx encode d.consumeMData slots) then
        found := found.push (i,p)
    accept found

def locateMany (ds enc : Term) (plan : Name) (lower : Lower) : Term.TermElabM Expr :=
  discover ds enc lower fun found => do
    if found.isEmpty then throwError "no compatible action for {plan}"
    Matches.ofPlans plan found

def locate (ds enc : Term) (family : String) (lower : Lower) : Term.TermElabM Expr :=
  discover ds enc lower fun found => do
    let #[(i,p)] := found | throwError "expected one {family} action, matches at {found.map Prod.fst}"
    mkAppM ``Located.mk #[mkNatLit i,p]

inductive Step where
  | read (slot tag : Nat)
  | send (call : Calls.Call) (amount : Source)
  | calc (op : Test)
  | limit (test : Test) (message : Option String)

def Step.json : Step → Json
  | .read slot tag => toJson ("read", slot, tag)
  | .send call amount => toJson ("send", call, amount.json)
  | .calc op => toJson ("calc", op.json)
  | .limit test msg => toJson ("limit", test.json, msg)

structure Plan where
  steps : List Step
  post : Update.Plan

private def normalize (term : Expr) : MetaM Expr := do
  let mut e := term
  for _ in [:32] do
    e := (← zetaReduce e.headBeta).headBeta.consumeMData
    if e.isAppOf ``Bind.bind || e.isAppOf ``liftM || e.isAppOf ``Pure.pure ||
       e.isAppOf ``DSL.Fixed.require || e.isAppOf ``insist ||
       e.isAppOf ``DSL.Checked.mul || e.isAppOf ``DSL.Checked.div ||
       e.isAppOf ``DSL.Checked.sub || e.isAppOf ``DSL.Checked.add then return e
    if let .reduced rhs ← reduceMatcher? e then
      e := rhs
      continue
    let some rhs ← unfoldDefinition? e | return e
    e := rhs
  throwError "too many nested helper definitions in payout"

structure Env where
  ctx : Expr
  encode : Expr
  method : Expr
  args : Array Expr
  slots : Array Expr
  temps : Array Expr := #[]
  steps : Array Expr := #[]

private def send (env : Env) (term : Expr) : MetaM Expr := do
  let f ← whnf term
  unless f.isAppOf ``Flow.call do throwError "expected an external payment, got {term}"
  let args ← elements (← mkAppM ``Request.args #[f.appFn!.appArg!])
  let #[amount] ← args.filterM (fun x => do
    return !(← isDefEq x (mkApp (mkConst ``Context.self) env.ctx)) &&
           !(← isDefEq x (mkApp (mkConst ``Context.sender) env.ctx))) |
    throwError "expected exactly one payment amount"
  let #[src] ← sources env.ctx env.args env.slots env.temps #[amount] | unreachable!
  let plan ← Calls.inspect env.slots env.ctx amount f
  unless ← isDefEq (← mkAppM ``Calls.Plan.result #[plan]) (toExpr "unit") do
    throwError "expected an acknowledged payment"
  mkAppM ``Step.send #[← mkAppM ``Calls.Plan.call #[plan],toExpr src]

partial def walk (env : Env) (term : Expr) (stack : List Expr := []) : MetaM Expr := do
  let e ← normalize term
  if e.isAppOf ``Bind.bind then
    return ← walk env e.appFn!.appArg! (e.appArg! :: stack)
  if e.isAppOf ``liftM then
    unless (← whnf (← inferType e.appArg!)).isAppOf ``Option do
      throwError "expected a lifted checked expression"
    return ← walk env e.appArg! stack
  let k :: rest := stack | do
    let post ← lowerContinuation env.ctx env.encode env.method e env.args env.slots env.temps
    return ← mkAppM ``Plan.mk #[← mkListLit (mkConst ``Step) env.steps.toList, post]
  if e.isAppOf ``Pure.pure || e.isAppOf ``Flow.done || e.isAppOf ``Option.some then
    return ← walk env (mkApp k e.appArg!) rest
  let bindWord := fun step => withLocalDeclD `v (mkConst ``Nat) fun v =>
    walk {env with temps := env.temps.push v, steps := env.steps.push step} (mkApp k v) rest
  let bindUnit := fun step =>
    walk {env with steps := env.steps.push step} (mkApp k (mkConst ``Unit.unit)) rest
  if e.isAppOf ``DSL.Fixed.require || e.isAppOf ``insist then
    let why := e.isAppOf ``insist
    let test := if why then e.appFn!.appFn!.appArg! else e.appFn!.appArg!
    let [op] ← comparisons env.ctx env.args env.slots env.temps test |
      throwError "expected one comparison in payout guard"
    let msg ← if why then do
      let s ← whnf e.appArg!
      if s.hasFVar then throwError "expected a constant guard reason"
      mkAppM ``Option.some #[s]
    else pure (toExpr (none : Option String))
    return ← bindUnit (← mkAppM ``Step.limit #[toExpr op,msg])
  let ty ← whnf (← inferType e)
  if ty.isAppOf ``Option then
    let op ← if e.isAppOf ``DSL.Checked.mul then pure Test.mul
             else if e.isAppOf ``DSL.Checked.div then pure Test.div
             else if e.isAppOf ``DSL.Checked.sub then pure Test.sub
             else if e.isAppOf ``DSL.Checked.add then pure Test.add
             else throwError "expected checked payout arithmetic, got {e}"
    let #[x,y] ← sources env.ctx env.args env.slots env.temps #[e.appFn!.appArg!,e.appArg!] |
      unreachable!
    return ← bindWord (← mkAppM ``Step.calc #[toExpr (op x y)])
  if ty.isAppOf ``Flow && (← isDefEq ty.appArg! (mkConst ``Nat)) then
    let (slot, tag) ← Calls.read0 env.slots e
    return ← bindWord (← mkAppM ``Step.read #[toExpr slot,tag])
  bindUnit (← send env e)

/-- Open a Fixed action over fresh calldata words. Each scalar or vector
consumes its ABI width, so the body sees typed arguments while the plan
records indices into the flattened list. The caller selects the method. -/
def withUintAction (state ctx encode d : Expr) (slots : Array Expr)
    (k : Env → Expr → MetaM Expr) : MetaM Expr := do
  let d := d.consumeMData
  unless d.isAppOfArity ``action 4 do throwError "expected a Fixed action"
  let fields ← elements d.appFn!.appArg!
  let widths ← fields.mapM fun f => do
    let layout ← elements (← mkAppM ``Field.layout #[f])
    if layout.isEmpty then throwError "expected a nonempty Fixed vector"
    for atom in layout do
      unless (← whnf atom).isConstOf ``Atom.uint do
        throwError "expected uint256 words in action calldata"
    return layout.size
  let decls := Array.replicate (widths.foldl Nat.add 0) (`arg, fun _ => pure (mkConst ``Nat))
  withLocalDeclsD decls fun args => do
    let mut fn := mkApp2 d.appArg! state ctx
    let mut xs ← mkListLit (mkConst ``Nat) args.toList
    for f in fields, n in widths do
      fn := mkApp fn (← mkAppM ``Field.decode #[f,xs])
      xs ← mkAppM ``List.drop #[toExpr n,xs]
    k {ctx,encode,method := d,args,slots} fn

elab "infer_payout " ds:term " selecting " ks:term " using " enc:term : term => do
  withSelection ds enc (some ks) fun state ctx encode slots methods => do
    let #[d] := methods | throwError "expected one payout action"
    withUintAction state ctx encode d slots fun env fn => walk env fn

-- A scalar local change can also be lowered by walk. Reserve automatic
-- selection here for a payout with both an external read and a payment.
elab "infer_payout " ds:term " using " enc:term : term =>
  locate ds enc "payout" fun state ctx encode d slots =>
    withUintAction state ctx encode d slots fun env fn => do
      let p ← walk env fn
      let steps ← elements (← mkAppM ``Plan.steps #[p])
      unless steps.any (·.isAppOf ``Step.read) && steps.any (·.isAppOf ``Step.send) do
        throwError "expected a read and a payment"
      return p

end Hence.IR.Auto.Payout
