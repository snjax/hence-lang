import FormalEVM.IR.Auto.InferRemote
import FormalEVM.EVM.Keccak
import FormalEVM.IR.Auto.InferUpdates
import Lean.Elab.Tactic.ElabTerm

/-! Untrusted lowering for a sequence of strict external calls per action. Plans describe
the requested call and the local result on success. They assume no token
behaviour. The bytecode checker must compare with the original endpoints. -/
namespace FormalEVM.IR.Auto

structure SendStep where
  target : Nat
  tag : Nat
  args : List String
  before : List Update.Test := []
  deriving Repr, DecidableEq

instance : Lean.ToJson SendStep where
  toJson s := Lean.Json.mkObj <| [
    ("target", Lean.toJson s.target), ("tag", Lean.toJson s.tag), ("args", Lean.toJson s.args)] ++
    (if s.before.isEmpty then [] else [("before", Lean.toJson (s.before.map Update.Test.json))])

structure SendPlan where
  name : String
  target : Nat
  tag : Nat
  args : List String
  types : List String
  writes : List (Nat × String)
  caller : Option Nat := none
  following : List SendStep := []
  reads : List Nat := []
  deriving Repr, DecidableEq

namespace SendPlan
open DSL.Fixed Lean Meta Elab Inference

def exportPlans (plans : List SendPlan) : IO Unit := do
  let rows := plans.map fun p => Json.mkObj <| [
    ("name", toJson p.name), ("target", toJson p.target), ("tag", toJson p.tag),
    ("args", toJson p.args), ("types", toJson p.types), ("writes", toJson p.writes)] ++
    (if p.reads.isEmpty then [] else [("reads", toJson p.reads)]) ++
    (if p.following.isEmpty then [] else [("following", toJson p.following)]) ++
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

private def kind (field : Expr) : MetaM Atom := do
  let ty ← whnf field
  if ty.isAppOf ``Field.scalar then
    let atom ← whnf ty.appArg!
    if atom.isConstOf ``Atom.uint then return .uint
    if atom.isConstOf ``Atom.address then return .address
  throwError "expected a uint256 or address field for a Fixed action, got {field}"

private abbrev Params := Array (Expr × Atom)

private def parameter (params : Params) (a : Expr) (expected : Option Atom := none) :
    MetaM String := do
  for (arg,ty) in params, i in [:params.size] do
    if ← isDefEq a arg then
      if let some wanted := expected then
        unless ty == wanted do
          throwError "external argument expects {wanted.abi}, input {i} is {ty.abi}"
      return "arg" ++ toString i
  throwError "expected a direct action input, got {a}"

/-- Both ABI types elaborate to Nat. Match the declared types at each
end of the call before forwarding a parameter, even under reordering. -/
private def argument (ctx : Expr) (params : Params) (temps : Array Expr) (field a : Expr) : MetaM String := do
  let ty ← kind field
  if ty == .address then
    if ← isDefEq a (mkApp (mkConst ``Context.self) ctx) then return "self"
    if ← isDefEq a (mkApp (mkConst ``Context.sender) ctx) then return "sender"
  if ty == .uint then
    for x in temps, i in [:temps.size] do
      if ← isDefEq a x then return "temp" ++ toString i
  parameter params a (some ty)

/-- State is committed only once, after a successful reply. Compare on
symbolic entry values even if the local result was computed before the call. -/
private def changes (slots : Array Expr) (params : Params) (temps : Array Expr) (encode result : Expr) :
    MetaM (List (Nat × String)) := do
  let done ← whnf result
  unless done.isAppOf ``Flow.done do
    throwError "expected a direct return or update after external calls"
  let r := done.appArg!
  unless (← elements (← mkAppM ``Result.logs #[r])).isEmpty &&
      (← elements (← mkAppM ``Result.values #[r])).isEmpty do
    throwError "unexpected events or return values after external call"
  let post ← elements (mkApp encode (← mkAppM ``Result.state #[r]))
  unless post.size == slots.size do throwError "state-dependent storage width"
  -- Visit the encoded post-state in slot order. Every RHS must be a direct
  -- ABI input or captured read result, so the stores are independent even when two use the same input.
  let mut writes := #[]
  for before in slots, after in post, i in [:slots.size] do
    unless ← isDefEq before after do
      let mut src := none
      for temp in temps, j in [:temps.size] do
        if ← isDefEq temp after then src := some ("temp" ++ toString j)
      writes := writes.push (i, ← src.getDM (parameter params after))
  return writes.toList

private def normalize (e : Expr) : MetaM Expr := do
  return (← zetaReduce e.headBeta).headBeta.consumeMData

private structure Inferred where
  plan : Expr
  headers : List Expr
  addresses : List Expr
  effect : Option Expr

private structure Call where
  target : Nat
  tag : Expr
  args : List String
  header : Expr
  address : Expr
  read : Bool
  before : List Update.Test

private partial def sequence (ctx : Expr) (slots operands : Array Expr) (params : Params)
    (temps : Array Expr) (body : Expr)
    (completeCalls : List Call → Array Expr → Expr → MetaM (Option Inferred))
    (acc : List Call := []) (before : List Update.Test := []) : MetaM (Option Inferred) := do
  unless body.isAppOf ``Bind.bind do throwError "expected an external call followed by a local result"
  let call := body.appFn!.appArg!.consumeMData
  let read := call.isAppOfArity ``readWord 4
  unless read || call.isAppOfArity ``transfer 3 || call.isAppOfArity ``transferFrom 4 || call.isAppOfArity ``send 1 do
    throwError "expected a strict boolean call or a uint256 read"
  let flow ← whnf call
  unless flow.isAppOf ``Flow.call do throwError "expected an external request"
  let req := flow.appFn!.appArg!
  let target ← position slots (← mkAppM ``Request.target #[req])
  -- The short readWord form computes its default ABI fields by mapping over
  -- symbolic arguments. Rebuild the closed header from their declared types.
  let header ← if read then do
      let types ← (← elements call.appArg!).mapM kind
      RemotePlan.requestHeader call.appFn!.appFn!.appArg! types
    else whnf (← mkAppM ``Request.method #[req])
  if header.hasFVar then throwError "expected a static external call signature"
  unless ← isDefEq (← mkAppM ``Header.view #[header]) (toExpr read) do
    throwError "wrong mutability for external request"
  let outputs ← elements (← mkAppM ``Header.outputs #[header])
  let output ← mkAppM ``Field.scalar #[mkConst (if read then ``Atom.uint else ``Atom.bool)]
  unless outputs.size == 1 && (← isDefEq outputs[0]! output) do
    throwError "expected one uint256 for a read or one bool for a mutable call"
  let fields ← elements (← mkAppM ``Header.inputs #[header])
  let values ← elements (← mkAppM ``Request.args #[req])
  unless fields.size == values.size do throwError "external call arity mismatch"
  let args ← (fields.zip values).mapM fun (field,a) => argument ctx params temps field a
  let tag ← mkAppM ``EVM.methodID #[← mkAppM ``Header.canonical #[header]]
  let acc := {target,tag,args := args.toList,header,address := slots[target]!,read,before} :: acc
  let resume (reply : Expr) (values : Array Expr) := do
    let rest ← normalize (mkApp body.appArg! reply)
    -- Consecutive requests may have local predicates or calculations between
    -- them. Keep these on the next step so they run only after this reply.
    if !rest.isAppOf ``Bind.bind then return ← completeCalls acc.reverse values rest
    Update.withTemps ctx (params.map Prod.fst) operands values rest fun next tests suffix => do
      if suffix.isAppOf ``Bind.bind then
        sequence ctx slots operands params next suffix completeCalls acc tests.toList
      else
        completeCalls acc.reverse values rest
  if read then
    withLocalDeclD `reply (mkConst ``Nat) fun x => resume x (temps.push x)
  else
    resume (mkConst ``Unit.unit) temps

/-- Specialize a point update to one of the permitted addresses. Test the
entire function on a fresh key before projecting it to the operand columns.
Independent replay still checks every storage cell. -/
private def bookValues (book state post : Expr) (owners : Array Expr) : MetaM (Array Expr) := do
  let before := mkApp book state
  let after := mkApp book post
  let cells := owners.map (mkApp before)
  if ← isDefEq before after then return cells
  withLocalDeclD `key (mkConst ``Nat) fun key => do
    let rhs ← normalize (mkApp (← whnf after) key)
    unless rhs.isAppOfArity ``ite 5 do
      throwError "expected a point update, got {rhs}"
    unless ← isDefEq rhs.appArg! (mkApp before key) do
      throwError "expected a single point update preserving all other keys, got {rhs}"
    for owner in owners, i in [:owners.size] do
      if ← isDefEq rhs.getAppArgs[1]! (← mkEq key owner) then
        let value ← mkLambdaFVars #[key] rhs.appFn!.appArg!
        return cells.set! i (mkApp value owner).headBeta
    throwError "expected a supported address key, got {rhs.getAppArgs[1]!}"

/-- Symbolic columns after the scalar prefix index operands, not physical
storage. External actions use only the sender column. -/
private def lowerBook (book state ctx encode d result : Expr) (args operands temps : Array Expr)
    (allowEmpty := true) (addresses : Array Expr := #[]) : MetaM Expr := do
  let owners := #[mkApp (mkConst ``Context.sender) ctx] ++ addresses
  Update.withTemps ctx args operands temps result fun values tests body => do
    let done ← whnf body
    unless done.isAppOf ``Flow.done do throwError "expected a local result after external calls"
    let post ← mkAppM ``Result.state #[done.appArg!]
    let fields ← elements (mkApp encode post)
    let cells ← bookValues book state post owners
    -- The terminal state is now known on the same temporary symbols. Feed
    -- the specialized post-state to the normal write and log lowering.
    let encoded ← mkListLit (mkConst ``Nat) (fields ++ cells).toList
    let terminal := Lean.mkLambda `_ .default (← inferType state) encoded
    let plan ← Update.lowerContinuation ctx terminal d body args operands values allowEmpty
    mkAppM ``Update.Plan.mk #[← mkAppM ``Update.Plan.header #[plan], toExpr tests.toList,
      ← mkAppM ``Update.Plan.writes #[plan], ← mkAppM ``Update.Plan.logs #[plan]]

/-- Keep the call sequence even when the local state is unchanged. A guard
before the first request still needs the pair that carries it to the backend. -/
private def effect? (leading : Array Update.Test) (post : Expr) : MetaM (Option Expr) := do
  if leading.isEmpty then
    let empty ← [``Update.Plan.tests, ``Update.Plan.writes, ``Update.Plan.logs].allM fun field => do
      return (← whnf (← mkAppM field #[post])).isAppOf ``List.nil
    if empty then return none
  return some (← mkAppM ``Prod.mk #[toExpr leading.toList,post])

private def withInputs {α : Type} [Inhabited α] (d : Expr) (k : Array Atom → Array Expr → MetaM α) :
    MetaM α := do
  let inputs ← elements d.appFn!.appArg!
  let types ← inputs.mapM kind
  let decls := inputs.map fun _ => (`arg,fun _ => pure (mkConst ``Nat))
  withLocalDeclsD decls (k types)

/-- Local columns are the sender followed by the address arguments in ABI
order. Never turn a uint256 into an address, even with a user guard. -/
elab "infer_book_updates " ds:term " using " enc:term " with_book " projection:term : term => do
  let book ← Term.elabTerm projection none
  Term.synthesizeSyntheticMVarsNoPostponing
  let book ← instantiateMVars book
  Update.withSelection ds enc none fun state ctx encode slots methods => do
    let sharedSlots := slots.push (mkApp2 book state (mkApp (mkConst ``Context.sender) ctx))
    let rows ← methods.mapM fun d => do
      let d := d.consumeMData
      unless d.isAppOfArity ``action 4 || d.isAppOfArity ``ackAction 4 do
        throwError "expected a local Fixed action, got {d}"
      withInputs d fun types args => do
        let addresses := (args.zip types).filterMap fun (x,t) => if t == .address then some x else none
        let operands := sharedSlots ++ addresses.map (mkApp (mkApp book state))
        let body := mkAppN d.appArg! (#[state,ctx] ++ args)
        lowerBook book state ctx encode d body args operands #[] false addresses
    mkListLit (mkConst ``Update.Plan) rows.toList

private def infer? (state ctx encode : Expr) (book : Option Expr) (slots : Array Expr) (d : Expr) :
    MetaM (Option Inferred) := do
  let d := d.consumeMData
  unless hasSend d do return none
  unless d.isAppOfArity ``action 4 do throwError "expected a Fixed action for an external call"
  withInputs d fun types vars => do
    let params := vars.zip types
    let mut body ← normalize (mkAppN d.appArg! (#[state,ctx] ++ vars))
    let mut caller := none
    if body.isAppOf ``Bind.bind then
      let pre := body.appFn!.appArg!.consumeMData
      if pre.isAppOf ``DSL.Fixed.require then
        if let some index ← observing? (authority slots ctx pre.appFn!.appArg!) then
          caller := some index
          body ← normalize (mkApp body.appArg! (mkConst ``Unit.unit))
    if body.isAppOf ``Bind.bind && !body.appFn!.appArg!.consumeMData.isAppOf ``liftM then
      let pre ← whnf body.appFn!.appArg!
      if pre.isAppOf ``Flow.done then
        body ← normalize (mkApp body.appArg! pre.appArg!)
    -- All arithmetic and predicates share the same entry-state cell across
    -- calls. Keep authority and external addresses restricted to scalar slots.
    let operands := match book with
      | some projection => slots.push (mkApp2 projection state (mkApp (mkConst ``Context.sender) ctx))
      | none => slots
    Update.withPrefix ctx vars operands body fun temps leading rest => do
      sequence ctx slots operands params temps rest fun calls temps result => do
        let first :: following := calls | throwError "missing external request"
        let more ← following.mapM fun c => mkAppM ``SendStep.mk #[toExpr c.target,c.tag,toExpr c.args,toExpr c.before]
        let tail ← mkListLit (mkConst ``SendStep) more
        let reads := (calls.zipIdx.filterMap fun (c,i) => if c.read then some i else none)
        let usePlan := book.isSome || result.isAppOf ``Bind.bind || !leading.isEmpty
        let effect ← if usePlan then
            let post ← match book with
              | some projection => lowerBook projection state ctx encode d result vars operands temps
              | none => Update.lowerContinuation ctx encode d result vars slots temps true
            effect? leading post
          else pure none
        let writes ← if usePlan then pure [] else changes slots params temps encode result
        let name ← mkAppM ``Header.name #[← mkAppM ``Endpoint.header #[d]]
        let plan ← mkAppM ``SendPlan.mk #[name,toExpr first.target,first.tag,toExpr first.args,
          toExpr (types.toList.map Atom.abi),toExpr writes,toExpr caller,tail,toExpr reads]
        return some ⟨plan, calls.map (·.header), calls.map (·.address),effect⟩

private def infer (ds enc : Term) (clause : Option Syntax) (project : Expr → List Inferred → MetaM Expr) :
    Term.TermElabM Expr := do
  let encode ← Term.elabTerm enc none
  let ty ← whnf (← inferType encode)
  unless ty.isForall do throwError "expected a storage encoder"
  let σ := ty.bindingDomain!
  let book ← clause.mapM fun c => do
    let ty ← mkArrow σ (← mkArrow (mkConst ``Nat) (mkConst ``Nat))
    Term.elabTermEnsuringType (⟨c[1]⟩ : Term) ty
  let methods ← Term.elabTermEnsuringType ds (mkApp (mkConst ``List [.zero]) (mkApp (mkConst ``Endpoint) σ))
  Term.synthesizeSyntheticMVarsNoPostponing
  let methods ← elements (← instantiateMVars methods)
  let book ← book.mapM instantiateMVars
  withLocalDeclD `state σ fun state => withLocalDeclD `ctx (mkConst ``DSL.Fixed.Context) fun ctx => do
    let slots ← elements (mkApp encode state)
    let rows ← methods.filterMapM fun d => infer? state ctx encode book slots d
    project state rows.toList

elab "infer_sends " ds:term " using " enc:term book:(group(" with_book " term))? : term =>
  infer ds enc (book.map (·.raw)) fun _ rows => mkListLit (mkConst ``SendPlan) (rows.map (·.plan))

elab "infer_send_updates " ds:term " using " enc:term book:(group(" with_book " term))? : term =>
  infer ds enc (book.map (·.raw)) fun _ rows => do
    let tests ← mkAppM ``List #[mkConst ``Update.Test]
    let pair ← mkAppM ``Prod #[tests, mkConst ``Update.Plan]
    mkListLit pair (rows.filterMap (·.effect))

elab "infer_call_interfaces " ds:term " using " enc:term book:(group(" with_book " term))? : term =>
  infer ds enc (book.map (·.raw)) fun _ rows => mkListLit (mkConst ``Header) (rows.flatMap (·.headers))

elab "infer_call_groups " ds:term " using " enc:term book:(group(" with_book " term))? : term =>
  infer ds enc (book.map (·.raw)) fun _ rows => do
    let ty ← mkAppM ``List #[mkConst ``Header]
    let groups ← rows.mapM fun row => mkListLit (mkConst ``Header) row.headers
    mkListLit ty groups

elab "infer_call_targets " ds:term " using " enc:term book:(group(" with_book " term))? " at " s:term : term => do
  let fn ← infer ds enc (book.map (·.raw)) fun state rows => do
    mkLambdaFVars #[state] (← mkListLit (mkConst ``Nat) (rows.flatMap (·.addresses)))
  let actual ← Term.elabTermEnsuringType s fn.bindingDomain!
  return (mkApp fn actual).headBeta

end SendPlan
end FormalEVM.IR.Auto
