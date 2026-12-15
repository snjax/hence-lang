import FormalEVM.IR.Auto.InferRemote
import FormalEVM.IR.Auto.InferUpdates

/-! Untrusted lowering for Fixed series of strict word queries.
The physical encoding is applied to a symbolic state. Each call supplies a
fresh symbol, never an assumed value. As with other candidate plans, replay
must check the final bytes against the endpoints independently. -/
namespace FormalEVM.IR.Auto.Series
open DSL.Fixed Lean Meta Elab Inference

structure Plan where
  name : String
  tag : Nat
  arg : String
  owner : Option Nat
  pairs : List (Nat × Nat)
  payer : Option Nat := none
  deriving Repr, Lean.ToJson

private def unique (xs : Array Expr) (x : Expr) : MetaM Nat := do
  let mut pos := none
  for y in xs, i in [:xs.size] do
    if ← isDefEq x y then
      if pos.isSome then throwError "ambiguous series slot for {x}"
      pos := some i
  let some i := pos | throwError "expected a series slot for {x}"
  return i

/-- Expose helper definitions but preserve the original binds. In particular
do not normalize a read bound to a continuation into one opaque Flow.call. -/
private def expose (term : Expr) : MetaM Expr := do
  let mut e := term
  for _ in [:32] do
    e := (← zetaReduce e.headBeta).headBeta.consumeMData
    if e.isAppOf ``Bind.bind || e.isAppOf ``Flow.call || e.isAppOf ``Flow.done ||
       e.isAppOf ``liftM || e.isAppOf ``ite then return e
    let some body ← unfoldDefinition? e | return e
    e := body
  throwError "series helper nesting too deep"

private structure Read where
  header : Expr
  arg : String
  target : Nat

private def inspect (slots : Array Expr) (ctx term : Expr) : MetaM Read := do
  let flow ← whnf term
  unless flow.isAppOf ``Flow.call do throwError "expected a series read, got {term}"
  let req := flow.appFn!.appArg!
  let target ← mkAppM ``Request.target #[req]
  let method ← mkAppM ``Request.method #[req]
  let name ← mkAppM ``Header.name #[method]
  let args ← mkAppM ``Request.args #[req]
  let #[value] ← elements args | throwError "expected one series address argument"
  let arg ← if ← isDefEq value (mkApp (mkConst ``Context.self) ctx) then pure "self"
            else if ← isDefEq value (mkApp (mkConst ``Context.sender) ctx) then pure "sender"
            else throwError "expected an address from the call context"
  let header ← RemotePlan.requestHeader name #[.address]
  let strict ← mkAppM ``readWord #[target,name,args,← mkAppM ``Header.inputs #[header]]
  unless ← isDefEq flow strict do throwError "expected a strict one-word view call"
  return ⟨header,arg,← unique slots target⟩

private def plan (d : Expr) (owner : Option Nat) (reads : Array Read) (outputs : Array Nat)
    (payers : Array Expr := #[]) : MetaM Expr := do
  let some r := reads[0]? | throwError "expected nonempty series"
  unless reads.size == outputs.size do throwError "missing series destination"
  for other in reads do
    unless other.arg == r.arg && (← isDefEq other.header r.header) do
      throwError "expected a common peer interface throughout the series"
  let name ← mkAppM ``Header.name #[← mkAppM ``Endpoint.header #[d]]
  let tag ← mkAppM ``EVM.methodID #[← mkAppM ``Header.canonical #[r.header]]
  let pairs := (reads.map (·.target)).zip outputs
  let payer ← if let some first := payers[0]? then do
    unless payers.size == reads.size do throwError "expected one payment per read"
    for h in payers do
      unless ← isDefEq h first do throwError "expected a common payment interface"
    mkAppM ``Option.some #[← mkAppM ``EVM.methodID #[← mkAppM ``Header.canonical #[first]]]
  else pure (toExpr (none : Option Nat))
  mkAppM ``Plan.mk #[name,tag,toExpr r.arg,toExpr owner,toExpr pairs.toList,payer]

private def difference (x y : Nat) : Flow Nat := do return ← DSL.Checked.sub x y

/-- The bound is inferred from the guard. Check every valid index on a
symbolic state before allowing base-plus-index addressing in the emitter. -/
private def inspectView (state ctx d : Expr) (slots : Array Expr) : MetaM Expr := do
  let #[field] ← elements d.appFn!.appFn!.appArg! | throwError "expected one series index"
  unless (← isDefEq field (mkApp (mkConst ``Field.scalar) (mkConst ``Atom.uint))) &&
         (← whnf d.appFn!.appArg!).isConstOf ``Atom.uint do
    throwError "expected a uint256 index and output"
  withLocalDeclD `index (mkConst ``Nat) fun arg => do
    let term ← expose (mkApp3 d.appArg! state ctx arg)
    Update.withPrefix ctx #[arg] slots term fun _ tests body => do
      let #[.lt (.arg 0) (.lit n)] := tests | throwError "expected a bounded series index"
      unless 0 < n && n ≤ slots.size do throwError "invalid series bound {n}"
      let mut reads := #[]
      let mut operands := #[]
      for i in [:n] do
        let step ← expose (body.replaceFVar arg (mkNatLit i))
        unless step.isAppOf ``Bind.bind do throwError "expected a bound series read"
        reads := reads.push (← inspect slots ctx step.appFn!.appArg!)
        let index ← withLocalDeclD `reply (mkConst ``Nat) fun x =>
          unique (slots.map (mkApp2 (mkConst ``difference) x)) (mkApp step.appArg! x)
        operands := operands.push index
      plan d none reads operands

private def payHeader (name : String) : Header :=
  ⟨name,[.scalar .address,.scalar .uint],[.scalar .bool],false⟩

/-- This writer continues on an empty return or one true word. Its target
is the same as the preceding read, and only a positive difference is sent. -/
private def payment (target sender : Nat) (header : Header) (amount : Nat) : Flow Unit :=
  .call ⟨target,header,[sender,amount]⟩ fun
    | .returned [1] => .done ()
    | .returned [] => .done ()
    | _ => .fail

private def positive {α : Type} (amount : Nat) (yes no : Flow α) : Flow α :=
  if amount > 0 then yes else no

/-- Lean can duplicate the continuation into both arms of an inline do-if.
Check the two continuations agree before visiting the common suffix once. -/
private def inspectPay (target ctx amount term : Expr) : MetaM (Expr × Expr) := do
  let branch ← expose term
  unless branch.isAppOf ``ite do throwError "expected a conditional payment"
  let yes := branch.appFn!.appArg!
  let no := branch.appArg!
  let body ← expose yes
  let step := if body.isAppOf ``Bind.bind then body.appFn!.appArg! else body
  let call ← whnf step
  unless call.isAppOf ``Flow.call do throwError "expected a positive payment call"
  let method ← mkAppM ``Request.method #[call.appFn!.appArg!]
  let name ← whnf (← mkAppM ``Header.name #[method])
  if name.hasFVar then throwError "expected a static payment method name"
  let header ← mkAppM ``payHeader #[name]
  let expected ← mkAppM ``payment #[target,mkApp (mkConst ``Context.sender) ctx,header,amount]
  unless (← isDefEq branch (← mkAppM ``positive #[amount,yes,no])) && (← isDefEq step expected) do
    throwError "unsupported payment condition, arguments or response"
  let after ← if body.isAppOf ``Bind.bind then pure (mkApp body.appArg! (mkConst ``Unit.unit))
              else mkAppM ``Flow.done #[mkConst ``Unit.unit]
  unless ← isDefEq after no do throwError "different payment continuations"
  return (header,no)

/-- Flatten nested monadic helpers in the order they execute. Either every
reply is stored once, or every reply is immediately used by a checked
difference and conditional send. Neither case permits unrelated effects. -/
private partial def collect (ctx encode d : Expr) (slots : Array Expr) (owner : Nat)
    (term : Expr) (ks : List Expr := []) (reads : Array Read := #[])
    (replies : Array Expr := #[]) (payments : Array (Nat × Expr) := #[]) : MetaM Expr := do
  let e ← expose term
  if e.isAppOf ``Bind.bind then
    return ← collect ctx encode d slots owner e.appFn!.appArg! (e.appArg! :: ks) reads replies payments
  let flow ← whnf e
  if let k :: rest := ks then
    if flow.isAppOf ``Flow.done then
      return ← collect ctx encode d slots owner (mkApp k flow.appArg!) rest reads replies payments
    if e.isAppOf ``liftM then
      unless reads.size == payments.size + 1 do throwError "expected an immediately preceding read"
      let some read := reads.back? | throwError "missing series read"
      let some reply := replies.back? | throwError "missing series reply"
      let some target := slots[read.target]? | throwError "missing payment target"
      let operand ← unique (slots.map (mkApp2 (mkConst ``difference) reply)) e
      return ← withLocalDeclD `amount (mkConst ``Nat) fun x => do
        let body ← expose (mkApp k x)
        let (branch, tail) := if body.isAppOf ``Bind.bind then
                                (body.appFn!.appArg!, body.appArg! :: rest)
                              else (body, rest)
        let (payer,next) ← inspectPay target ctx x branch
        collect ctx encode d slots owner next tail reads replies (payments.push (operand,payer))
    let next ← inspect slots ctx flow
    return ← withLocalDeclD `reply (mkConst ``Nat) fun x =>
      collect ctx encode d slots owner (mkApp k x) rest (reads.push next) (replies.push x) payments
  unless flow.isAppOf ``Flow.done do throwError "expected a final series update"
  let result := flow.appArg!
  unless (← elements (← mkAppM ``Result.logs #[result])).isEmpty &&
         (← elements (← mkAppM ``Result.values #[result])).isEmpty do
    throwError "expected no events or return values in series update"
  let post ← elements (mkApp encode (← mkAppM ``Result.state #[result]))
  unless post.size == slots.size do throwError "state-dependent storage width"
  let outputs ← if payments.isEmpty then replies.mapM (unique post) else pure #[]
  for old in slots, new in post, i in [:slots.size] do
    unless outputs.contains i || (← isDefEq old new) do
      throwError "unrelated storage change at slot {i}"
  if payments.isEmpty then plan d (some owner) reads outputs
  else plan d (some owner) reads (payments.map Prod.fst) (payments.map Prod.snd)

private def infer (state ctx encode d : Expr) (slots : Array Expr) : MetaM Expr := do
  let d := d.consumeMData
  if d.isAppOfArity ``query 5 then return ← inspectView state ctx d slots
  unless d.isAppOfArity ``action 4 && (← elements d.appFn!.appArg!).isEmpty do
    throwError "expected a parameterless series action"
  let term ← expose (mkApp2 d.appArg! state ctx)
  Update.withPrefix ctx #[] slots term fun _ tests body => do
    let #[.eq .caller (.slot owner)] := tests | throwError "expected a sender check"
    collect ctx encode d slots owner body

inductive Kind where
  | view | commit | payout
  deriving BEq, Repr

/-- Classification follows from the same plan that emits the calls. A payout
requires a validated conditional payment for every read in the series. -/
def Plan.kind (p : Plan) : Kind :=
  if p.owner.isNone then .view else if p.payer.isSome then .payout else .commit

structure Rows where
  entries : List (Nat × Plan)

def Rows.group (rows : Rows) (kind : Kind) : List (Nat × Plan) :=
  rows.entries.filter fun (_,p) => p.kind == kind

def Rows.indices (rows : Rows) (kind : Kind) : List Nat :=
  (rows.group kind).map Prod.fst

/-- Keep the same order for the shared reader, snapshots and payment paths
as for replay. Within each family, keep the original declaration order. -/
def Rows.plans (rows : Rows) : List Plan :=
  (rows.group .view ++ rows.group .commit ++ rows.group .payout).map Prod.snd

/-- Only complete symbolic lowerings become candidates. Other methods need
their own compiler and remain subject to the independent coverage check. -/
elab "infer_series_rows " ds:term " using " enc:term : term =>
  Update.withSelection ds enc none fun state ctx encode slots methods => do
    let mut pairs := #[]
    for d in methods, i in [:methods.size] do
      if let some p ← observing? (infer state ctx encode d slots) then
        pairs := pairs.push (← mkAppM ``Prod.mk #[mkNatLit i,p])
    let pair ← mkAppM ``Prod #[mkConst ``Nat, mkConst ``Plan]
    mkAppM ``Rows.mk #[← mkListLit pair pairs.toList]

elab "infer_series " ds:term " selecting " indices:term " using " enc:term : term =>
  Update.withSelection ds enc (some indices) fun state ctx encode slots methods => do
    let rows ← methods.mapM fun d => infer state ctx encode d slots
    mkListLit (mkConst ``Plan) rows.toList

end FormalEVM.IR.Auto.Series
