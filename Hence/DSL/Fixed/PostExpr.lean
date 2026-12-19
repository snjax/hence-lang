import Hence.DSL.Source.Expressions
import Hence.DSL.Fixed.Protocol
import Lean.Elab.Tactic.ElabTerm

/-! A postcondition is closed data. Names resolve against the state record
and the declared method, independently of enclosing Lean declarations. -/
namespace Hence.DSL.Fixed.PostExpr
open Lean Meta Elab

private structure Scope where
  fields : List (String × Name)
  types : Source.Catalog
  names : Source.Bindings
  input : Lean.Expr
  output : Lean.Expr
  actuals : List (String × Lean.Expr) := []
  message : Option Lean.Expr := none
  sends : Bool := false

private def Scope.project (ctx : Scope) (s : Lean.Expr) (field : String) : MetaM Lean.Expr := do
  let some proj := ctx.fields.lookup field | throwError "unknown field {field}"
  let value ← mkAppM proj #[s]
  unless ← isDefEq (← inferType value) (mkConst ``Nat) do
    throwError "expected UInt at {field}"
  return value

private def Scope.value (ctx : Scope) : DSL.Expr → MetaM Lean.Expr
  | .scalar n => ctx.project ctx.input n
  | .field n (.arg 0) => ctx.project ctx.output n
  | .field n (.arg 1) => do
    let some value := ctx.actuals.lookup n | throwError "unknown ABI argument {n}"
    return value
  | .sender => do
    let some c := ctx.message | throwError "expected a method for msg.sender"
    mkAppM ``DSL.Fixed.Context.sender #[c]
  | .field "self" (.arg 2) => do
    let some c := ctx.message | throwError "expected a method for msg.self"
    mkAppM ``DSL.Fixed.Context.self #[c]
  | .lit n => return mkRawNatLit n
  | .add a b => do return mkNatAdd (← ctx.value a) (← ctx.value b)
  | .sub a b => do
    return mkNatSub (← ctx.value a) (← ctx.value b)
  | .mul a b => do return mkNatMul (← ctx.value a) (← ctx.value b)
  | .div a b => do
    if ctx.sends then throwError "division is only available in postconditions"
    return mkApp2 (mkConst ``Nat.div) (← ctx.value a) (← ctx.value b)
  | _ => throwError "expected a UInt field, result.field, decimal literal, +, -, * or /"

-- Assertions use unbounded Nat. Every subtraction and
-- division must be defined on a successful transition, including operands
-- inside a larger product. Never allow a truncated difference or a zero
-- denominator to turn a wrong quote into an equality.
private def Scope.domain (ctx : Scope) : DSL.Expr → MetaM (List Lean.Expr)
  | .sub a b => do
    let guard := mkApp4 (mkConst ``LE.le [.zero]) (mkConst ``Nat)
      (mkConst ``instLENat) (← ctx.value b) (← ctx.value a)
    return (← ctx.domain a) ++ (← ctx.domain b) ++ [guard]
  | .div a b => do
    let guard := mkApp4 (mkConst ``LT.lt [.zero]) (mkConst ``Nat)
      (mkConst ``instLTNat) (mkRawNatLit 0) (← ctx.value b)
    return (← ctx.domain a) ++ (← ctx.domain b) ++ [guard]
  | .add a b | .mul a b | .le a b | .lt a b | .eq a b | .ne a b => do
    return (← ctx.domain a) ++ (← ctx.domain b)
  | _ => pure []

private def Scope.comparison (ctx : Scope) : DSL.Expr → MetaM Lean.Expr
  | .eq a b => do mkEq (← ctx.value a) (← ctx.value b)
  | .ne a b => do mkAppM ``Ne #[← ctx.value a, ← ctx.value b]
  -- A local typeclass instance must not redefine the order on words.
  | .le a b => do
    return mkApp4 (mkConst ``LE.le [.zero]) (mkConst ``Nat)
      (mkConst ``instLENat) (← ctx.value a) (← ctx.value b)
  | .lt a b => do
    return mkApp4 (mkConst ``LT.lt [.zero]) (mkConst ``Nat)
      (mkConst ``instLTNat) (← ctx.value a) (← ctx.value b)
  | _ => throwError "expected a comparison"

-- Try a comparison first so arithmetic parentheses stay with Source.condition.
-- Only parentheses around propositions and right-associative && are added here.
private def Scope.read (ctx : Scope) : Nat → Source.Tokens → MetaM (Lean.Expr × Source.Tokens)
  | 0, _ => throwError "postcondition exceeds nesting limit"
  | k+1, ts => do
    let (p, rest) ← match Source.condition ctx.types ctx.names ts with
      | .ok (e, rest) => pure ((← ctx.domain e).foldr mkAnd (← ctx.comparison e), rest)
      | .error err => do
        let "(" :: inner := ts | throwError "{err}"
        let (p, ")" :: tail) ← ctx.read k inner | throwError "expected )"
        pure (p, tail)
    let "&&" :: more := rest | return (p, rest)
    let (q, tail) ← ctx.read k more
    return (mkAnd p q, tail)

/-- Select the declared endpoint before looking at its curried binders.
    Never infer argument order from occurrences in the assertion. -/
private def signature (methods : Lean.Expr) (label : String) : MetaM (List (String × Nat)) := do
  let mut remaining := methods
  let mut found := none
  repeat
    remaining ← whnf remaining
    if remaining.isAppOf ``List.nil then break
    unless remaining.isAppOfArity ``List.cons 3 do throwError "expected a static method table"
    let row := remaining.appFn!.appArg!.consumeMData
    remaining := remaining.appArg!
    unless row.isAppOfArity ``action 4 || row.isAppOfArity ``query 5 do
      throwError "expected a declared Fixed action or view"
    let parts := row.getAppArgs
    unless ← isDefEq parts[1]! (toExpr label) do continue
    if found.isSome then throwError "duplicate method {label}"
    let mut body := parts.back!.consumeMData
    let mut fields := parts[2]!
    for _ in [:2] do
      unless body.isLambda do throwError "expected state and message binders"
      body := body.bindingBody!.consumeMData
    let mut ns := []
    let mut offset := 0
    repeat
      fields ← whnf fields
      if fields.isAppOf ``List.nil then break
      unless fields.isAppOfArity ``List.cons 3 && body.isLambda do
        throwError "expected one binder per ABI field in {label}"
      let field := fields.appFn!.appArg!
      let key := body.bindingName!.eraseMacroScopes.toString
      if (← isDefEq field (mkApp (mkConst ``Field.scalar) (mkConst ``Atom.uint))) ||
         (← isDefEq field (mkApp (mkConst ``Field.scalar) (mkConst ``Atom.address))) then
        if (ns : List (String × Nat)).lookup key |>.isSome then throwError "duplicate ABI name {key}"
        ns := (key, offset) :: ns
      let shape ← whnf field
      if shape.isAppOfArity ``Field.vector 2 then
        let some n ← getNatValue? shape.appArg! | throwError "expected a fixed ABI width"
        offset := offset + n
      else if shape.isAppOfArity ``Field.scalar 1 then offset := offset + 1
      else throwError "unsupported ABI field"
      fields := fields.appArg!
      body := body.bindingBody!.consumeMData
    found := some ns
  let some ns := found | throwError "unknown method {label}"
  return ns

def word : List Nat → Nat → Nat
  | x :: _, 0 => x
  | _ :: xs, n+1 => word xs n
  | [], _ => 0

-- The common parser treats msg.sender as a Solidity address. The fixed
-- model represents it as a bounded Nat, like other address projections.
private def messageTokens : Source.Tokens → Source.Tokens
  | "msg" :: "." :: "sender" :: rest => "$sender" :: messageTokens rest
  | t :: rest => t :: messageTokens rest
  | [] => []

/-- Closed ABI constructors keep the expected calls independent of the
    interface used by the implementation. -/
def payment (token dst amount : Nat) : Request :=
  ⟨token, ⟨"transfer", [.scalar .address, .scalar .uint], [.scalar .bool], false⟩, [dst, amount]⟩

def collect (token src dst amount : Nat) : Request :=
  ⟨token, ⟨"transferFrom", [.scalar .address, .scalar .address, .scalar .uint],
    [.scalar .bool], false⟩, [src, dst, amount]⟩

/-- A successful trace must establish the domain of every argument, even
    when its value cancels out of the final ABI word. -/
structure Expected where
  defined : Prop
  calls : List Request

private def Scope.requests (ctx : Scope) : Nat → Source.Tokens → MetaM (List Lean.Expr × List Lean.Expr)
  | 0, _ => throwError "too many sends"
  | n+1, target :: "." :: method :: ts => do
    let token ← ctx.project ctx.input target
    let .ok (args, tail) := Source.arguments (Source.value ctx.types ctx.names) ts
      | throwError "expected send arguments"
    let guards := (← args.mapM fun v => ctx.domain v.expr).flatten
    let words ← args.mapM fun v => ctx.value v.expr
    let req ← match method, words with
      | "transfer", [dst, amount] => pure (mkApp3 (mkConst ``payment) token dst amount)
      | "transferFrom", [src, dst, amount] => pure (mkApp4 (mkConst ``collect) token src dst amount)
      | _, _ => throwError "expected transfer(to, amount) or transferFrom(from, to, amount)"
    if tail.isEmpty then return (guards, [req])
    let "," :: rest := tail | throwError "expected , between sends"
    let (more, calls) ← ctx.requests n rest
    return (guards ++ more, req :: calls)
  | _, _ => throwError "expected token.transfer or token.transferFrom"

private def compile (σ : Ident) (q : StrLit) (call : Option (Ident × StrLit))
    (sends : Bool := false) :
    Term.TermElabM Lean.Expr := withRef q do
  let type ← Term.elabType σ
  let some name := type.constName? | throwErrorAt σ "expected a state record"
  let env ← getEnv
  unless isStructure env name do throwErrorAt σ "expected a state record"
  let fields ← (getStructureFields env name).toList.mapM fun f => do
    let some proj := getProjFnForField? env name f | throwError "no projection for {f}"
    return (f.toString, proj)
  let .ok ts := Source.tokenize (q.getString.toUTF8.data.toList.map UInt8.toNat)
    | throwError "invalid characters in postcondition"
  -- Source folds literal powers before producing an AST.
  if ts.contains "^" then throwError "powers are not supported in postconditions"
  let types : Source.Catalog := {entities := [("result", fields.map Prod.fst)]}
  let names : Source.Bindings := ("result", ⟨.entity "result", .arg 0, false⟩) ::
    fields.map fun (n, _) => (n, ⟨.nat, .scalar n, false⟩)
  withLocalDeclD `s type fun s => withLocalDeclD `t type fun t => do
    let ctx : Scope := { fields, types, names, input := s, output := t }
    let some (methods, label) := call | do
      let (p, []) ← ctx.read 64 ts | throwError "trailing input in postcondition"
      return ← mkLambdaFVars #[s, t] p
    let endpoints ← Term.elabTermEnsuringType methods
      (mkApp (mkConst ``List [.zero]) (mkApp (mkConst ``Endpoint) type))
    let params ← signature endpoints label.getString
    withLocalDeclD `c (mkConst ``DSL.Fixed.Context) fun c =>
      withLocalDeclD `xs (mkApp (mkConst ``List [.zero]) (mkConst ``Nat)) fun xs => do
        let actuals := params.map fun (n, i) => (n, mkApp2 (mkConst ``word) xs (toExpr i))
        let types : Source.Catalog := {entities :=
          ("args", params.map Prod.fst) :: ("msg", ["self"]) :: types.entities}
        let names : Source.Bindings :=
          ("$sender", ⟨.nat, .sender, false⟩) :: ("msg", ⟨.entity "msg", .arg 2, false⟩) ::
          ("args", ⟨.entity "args", .arg 1, false⟩) :: names
        let full := {ctx with types, names, actuals, message := some c, sends}
        if sends then
          let (guards, calls) ← full.requests 16 (messageTokens ts)
          let expected := mkApp2 (mkConst ``Expected.mk) (guards.foldr mkAnd (mkConst ``True))
            (← mkListLit (mkConst ``Request) calls)
          return ← mkLambdaFVars #[s, c, xs, t] expected
        let (p, []) ← full.read 64 (messageTokens ts) | throwError "trailing input in postcondition"
        mkLambdaFVars #[s, c, xs, t] p

elab "fixed_post " σ:ident " from " q:str : term => compile σ q none

elab "fixed_call_post " σ:ident " using " methods:ident label:str " from " q:str : term =>
  compile σ q (some (methods, label))

elab "fixed_sends " σ:ident " using " methods:ident label:str " from " q:str : term =>
  compile σ q (some (methods, label)) true

end Hence.DSL.Fixed.PostExpr
