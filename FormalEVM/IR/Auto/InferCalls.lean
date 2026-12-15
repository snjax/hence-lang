import FormalEVM.DSL.Fixed.Send
import FormalEVM.IR.Auto.InferRemote

/-! Untrusted lowering of small external-call helpers, independent of any
endpoint or router. Inspect all indices on symbolic state, context and amount.
A candidate must still pass the normal bytecode replay. -/
namespace FormalEVM.IR.Auto.Calls
open DSL.Fixed Lean Meta Elab Inference

structure Call where
  slot : Nat
  tag : Nat
  args : List String
  policy : String
  deriving Lean.ToJson

structure Plan where
  call : Call
  result : String
  meter : Option Call
  deriving Lean.ToJson

private def request (term : Expr) : MetaM Expr := do
  let flow ← whnf term
  unless flow.isAppOf ``Flow.call do throwError "expected an external request"
  return flow.appFn!.appArg!

private def address (slots : Array Expr) (target : Expr) : MetaM Nat := do
  let mut locations := #[]
  for slot in slots, i in [:slots.size] do
    if ← isDefEq slot target then locations := locations.push i
  let #[i] := locations | throwError "expected one storage slot for external target {target}"
  return i

private def selector (h : Expr) : MetaM Expr := do
  mkAppM ``EVM.methodID #[← mkAppM ``Header.canonical #[h]]

/-- Identify a strict nullary word query inside another inferred computation. -/
def read0 (slots : Array Expr) (term : Expr) : MetaM (Nat × Expr) := do
  let req ← request term
  let target ← mkAppM ``Request.target #[req]
  let name ← mkAppM ``Header.name #[← mkAppM ``Request.method #[req]]
  let header ← RemotePlan.requestHeader name #[]
  let word ← mkAppM ``readWord #[target,name,toExpr ([] : List Nat),← mkAppM ``Header.inputs #[header]]
  unless ← isDefEq term word do throwError "expected a strict nullary word query"
  return (← address slots target, ← selector header)

private def signature (name : String) (args : List String) (isView : Bool) : Header :=
  let fields := args.map fun a => Field.scalar (if a == "amount" then .uint else .address)
  ⟨name,fields,[.scalar (if isView then .uint else .bool)],isView⟩

private def describe (slots : Array Expr) (ctx amount req : Expr) (policy : String) : MetaM Expr := do
  let target ← address slots (← mkAppM ``Request.target #[req])
  let method ← mkAppM ``Request.method #[req]
  let name ← whnf (← mkAppM ``Header.name #[method])
  if name.hasFVar then throwError "expected a static external interface"
  let args ← (← elements (← mkAppM ``Request.args #[req])).mapM fun x => do
    if ← isDefEq x amount then return "amount"
    if ← isDefEq x (mkApp (mkConst ``Context.self) ctx) then return "self"
    if ← isDefEq x (mkApp (mkConst ``Context.sender) ctx) then return "sender"
    throwError "unsupported external argument {x}"
  let header ← mkAppM ``signature #[name,toExpr args.toList,toExpr (policy == "word")]
  unless ← isDefEq method header do throwError "incompatible external interface {method}"
  mkAppM ``Call.mk #[toExpr target,← selector header,toExpr args.toList,toExpr policy]

private def word (req : Request) : Flow Nat :=
  readWord req.target req.method.name req.args req.method.inputs

private def move (req : Request) (optional : Bool) : Flow Unit :=
  .call req fun
    | .returned [1] => .done ()
    | .returned [] => if optional then .done () else .fail
    | _ => .fail

private def credit (req : Request) (amount : Nat) : Flow Nat := do
  move req true
  return amount

private def measured (meter req : Request) : Flow Nat := do
  let start ← word meter
  move req true
  return ← DSL.Checked.sub (← word meter) start

def inspect (slots : Array Expr) (ctx amount term : Expr) : MetaM Expr := do
  let flow ← whnf term
  let req ← request flow
  let noMeter ← mkAppOptM ``Option.none #[some (mkConst ``Call)]
  let simple := fun policy result => do
    let call ← describe slots ctx amount req policy
    mkAppM ``Plan.mk #[call,toExpr (result : String),noMeter]
  if ← isDefEq flow (← mkAppM ``word #[req]) then return ← simple "word" "word"
  if ← isDefEq flow (← mkAppM ``DSL.Fixed.send #[req]) then return ← simple "true" "unit"
  for optional in [false,true] do
    if ← isDefEq flow (← mkAppM ``move #[req,toExpr optional]) then
      return ← simple (if optional then "optional" else "true") "unit"
  if ← isDefEq flow (← mkAppM ``credit #[req,amount]) then return ← simple "optional" "amount"
  -- A successful probe only locates the second request. Check the complete
  -- flow (all replies, both queries, subtraction and failures) before use.
  let reply ← mkAppM ``Reply.returned #[toExpr [(0 : Nat)]]
  let write ← request (mkApp flow.appArg! reply)
  unless ← isDefEq flow (← mkAppM ``measured #[req,write]) do
    throwError "unsupported external call continuation"
  let meter ← describe slots ctx amount req "word"
  let call ← describe slots ctx amount write "optional"
  mkAppM ``Plan.mk #[call,toExpr "delta",← mkAppM ``Option.some #[meter]]

/-- Normalize helpers of state, context, optional index and one amount.
A wrapper can ignore unused parameters. The result is one plan per index. -/
syntax "infer_call " term " using " term (" for_indices " num)? : term

elab_rules : term
| `(infer_call $fn:term using $enc:term $[for_indices $indices:num]?) => do
  let encode ← Term.elabTerm enc none
  let ty ← whnf (← inferType encode)
  unless ty.isForall do throwError "expected a storage encoder"
  let σ := ty.bindingDomain!
  let result ← mkFreshExprMVar (mkSort .one)
  let n := indices.map (·.getNat)
  let nat := mkConst ``Nat
  let out := mkApp (mkConst ``Flow) result
  let tail ← mkArrow nat out
  let args ← if n.isSome then mkArrow nat tail else pure tail
  let body ← mkArrow (mkConst ``DSL.Fixed.Context) args
  let fn ← Term.elabTermEnsuringType fn (← mkArrow σ body)
  Term.synthesizeSyntheticMVarsNoPostponing
  let fn ← instantiateMVars fn
  withLocalDeclD `s σ fun state => withLocalDeclD `c (mkConst ``DSL.Fixed.Context) fun ctx =>
    withLocalDeclD `n nat fun amount => do
      let slots ← elements (mkApp encode state)
      let mut plans := #[]
      let count := n.getD 1
      unless 0 < count && count ≤ slots.size do throwError "invalid external index count"
      for i in [:count] do
        let f := mkApp2 fn state ctx
        let f := if n.isSome then mkApp f (mkNatLit i) else f
        plans := plans.push (← inspect slots ctx amount (mkApp f amount))
      mkListLit (mkConst ``Plan) plans.toList

end FormalEVM.IR.Auto.Calls
