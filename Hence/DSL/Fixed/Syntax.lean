import Hence.DSL.Fixed.Protocol
import Hence.DSL.Fixed.Transfer
import Lean.Elab.Tactic.ElabTerm

namespace Hence.DSL.Fixed
open Lean Meta

declare_syntax_cat wireTy
declare_syntax_cat wireEntry
scoped syntax ident : wireTy
scoped syntax ident "[" num "]" : wireTy
scoped syntax "view" ident "(" (ident ":" wireTy),* ")" ":" ident "=>" term : wireEntry
scoped syntax "external" ident "(" (ident ":" wireTy),* ")" "=>" term : wireEntry
scoped syntax "external" ident "(" (ident ":" wireTy),* ")" ":" &"bool" "=>" term : wireEntry
scoped syntax "api" "(" ident "," ident ")" "{" wireEntry* "}" : term
scoped syntax "creation" "(" ident ")" "(" (ident ":" wireTy),* ")" "=>" term : term

-- Recognize the elaborated operation, including direct calls such as Nat.sub.
-- The arity counts implicit parameters before the two operands.
private def partialOp : Name → Option (Name × Nat)
  | ``Nat.sub => some (``Nat.sub, 0)
  | ``Nat.div => some (``Nat.div, 0)
  | ``Nat.mod => some (``Nat.mod, 0)
  | ``Sub.sub => some (``Nat.sub, 2)
  | ``Div.div => some (``Nat.div, 2)
  | ``Mod.mod => some (``Nat.mod, 2)
  | ``HSub.hSub => some (``Nat.sub, 4)
  | ``HDiv.hDiv => some (``Nat.div, 4)
  | ``HMod.hMod => some (``Nat.mod, 4)
  | _ => none

-- Don't let a local helper hide a raw operation from the contract syntax.
-- Imported Lean libraries are part of the author's trusted specification.
private def checkHelpers (root : Lean.Expr) : MetaM Unit := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := root.getUsedConstants.toList
  while let name :: rest := todo do
    todo := rest
    if seen.contains name || (env.getModuleIdxFor? name).isSome then continue
    seen := seen.insert name
    let some (.defnInfo decl) := env.find? name | continue
    for dep in decl.value.getUsedConstants do
      if (partialOp dep).isSome then
        throwError "unchecked arithmetic in {name}, put it directly in the invariant or use checked"
      todo := dep :: todo

-- Check both the value and the substituted body of a let. Even an unused
-- expression must be defined. Inspect saturated operations as a unit.
private partial def visitArithmetic (root : Lean.Expr) (check : Lean.Expr → MetaM Unit) :
    MetaM Unit := do
  root.forEach' fun e => do
    if let .letE _ _ value body _ := e then
      visitArithmetic value check
      visitArithmetic (body.instantiate1 value) check
      return false
    let some name := e.getAppFn.constName? | return true
    let some (op, arity) := partialOp name | return true
    unless e.getAppNumArgs == arity + 2 do
      throwError "partial arithmetic operators require both operands in a Fixed contract"
    let fn := e.appFn!.appFn!
    if fn.hasLooseBVars || !(← withReducibleAndInstances <| isDefEqGuarded fn (mkConst op)) then
      throwError "expected standard Nat arithmetic in a Fixed contract"
    let x := e.appFn!.appArg!
    let y := e.appArg!
    visitArithmetic x check
    visitArithmetic y check
    if op == ``Nat.sub then check (mkNatLE y x)
    else check (mkApp4 (mkConst ``LT.lt [.zero]) (mkConst ``Nat)
      (mkConst ``instLTNat) (mkRawNatLit 0) y)
    return false

/-- A domain obligation belongs outside the predicate, including negations
    and disjunctions. Never hoist a bound variable out of its scope. -/
elab "fixed_predicate% " body:term : term => do
  let p ← Elab.Term.elabTermAndSynthesize body (some (mkSort .zero))
  checkHelpers p
  let guards ← IO.mkRef #[]
  visitArithmetic p fun guard => do
    if guard.hasLooseBVars then
      throwErrorAt body "partial arithmetic under a binder requires a total reformulation"
    guards.modify (·.push guard)
  return (← guards.get).foldr mkAnd p

-- Checked.sub/div already carry failure in the Flow itself.
elab "fixed_execution% " body:term : term <= expected => do
  let result ← Elab.Term.elabTermAndSynthesize body expected
  checkHelpers result
  visitArithmetic result fun _ =>
    throwErrorAt body "unchecked arithmetic in Fixed code, use a checked binding for subtraction or division"
  return result

/-- An optional state condition. Like the rest of this syntax it only
elaborates to a definition. The compiler proves its preservation. -/
scoped syntax "invariant" "(" ident ")" ":=" term : command

macro_rules
  | `(invariant ($s:ident) := $body:term) => do
    let name := mkIdent `invariant
    let state := mkIdent `State
    `(def $name ($s : $state) : Prop := fixed_predicate% $body)

private def atom (t : Ident) : MacroM Term :=
  match t.getId.toString with
  | "address" => `(Atom.address)
  | "uint256" => `(Atom.uint)
  | "int128" => `(Atom.int128)
  | "bool" => `(Atom.bool)
  | _ => Macro.throwErrorAt t "expected address, uint256, bool or int128"

def abiField : TSyntax `wireTy → MacroM Term
  | `(wireTy| $t:ident) => do `(Field.scalar $(← atom t))
  | `(wireTy| $t:ident [$n:num]) => do
    if n.getNat = 0 then Macro.throwErrorAt n "empty fixed array"
    `(Field.vector $(← atom t) $n)
  | _ => Macro.throwUnsupported

/-- Leave effectful syntax in its expected monad. For other terms try the
original type first, so helpers returning Flow need no extra annotation. -/
private def viewResult (body : Term) : MacroM Term :=
  match body with
  | `(do $_:doSeq) | `(pure $_) => `(show Flow Nat from $body)
  | _ => `(show Flow Nat from by
      first
      | exact $body
      | exact pure (show Nat from $body))

private def entry (s c : Ident) : TSyntax `wireEntry → MacroM Term
  | `(wireEntry| view $name:ident ($[$xs:ident : $ts:wireTy],*) : $ty:ident => $b) => do
    let name := Syntax.mkStrLit name.getId.toString
    let fields ← ts.mapM abiField
    `(query $name [$fields,*] $(← atom ty) fun $s $c $xs* => $(← viewResult b))
  | `(wireEntry| external $name:ident ($[$xs:ident : $ts:wireTy],*) => $b) => do
    let name := Syntax.mkStrLit name.getId.toString
    let fields ← ts.mapM abiField
    `(action $name [$fields,*] fun $s $c $xs* => (show Flow _ from $b))
  | `(wireEntry| external $name:ident ($[$xs:ident : $ts:wireTy],*) : bool => $b) => do
    let name := Syntax.mkStrLit name.getId.toString
    let fields ← ts.mapM abiField
    `(ackAction $name [$fields,*] fun $s $c $xs* => (show Flow _ from $b))
  | _ => Macro.throwUnsupported

macro_rules
  | `(api ($s:ident, $c:ident) { $es:wireEntry* }) => do
    let entries ← es.mapM (entry s c)
    `(fixed_execution% [$entries,*])
  | `(creation ($c:ident) ($[$xs:ident : $ts:wireTy],*) => $b) => do
    let fields ← ts.mapM abiField
    `(fixed_execution% (boot [$fields,*] fun $c $xs* => (show Flow _ from $b)))

/-- One simultaneous assignment. Every expression and log reads the entry
state. A checked change fails before any write if its result is out of range. -/
declare_syntax_cat wireWrite
declare_syntax_cat wireLog
scoped syntax ident "=" term : wireWrite
scoped syntax ident "+=" term : wireWrite
scoped syntax ident "-=" term : wireWrite
scoped syntax ident "[" term "]" "+=" term : wireWrite
scoped syntax ident "[" term "]" "-=" term : wireWrite
scoped syntax ident "[" term "]" "=" term : wireWrite
scoped syntax ident "[" term "," term "]" "=" term : wireWrite
scoped syntax ident "[" term "," term "]" "-=" term : wireWrite
scoped syntax ident "[" term "," term "]" "-=" term:max &"unless" &"max" : wireWrite
scoped syntax ident "(" term,* ")" : wireLog
scoped syntax "update" ident "{" wireWrite,+ "}" (&"emit" wireLog)* : term

private def eventTerm : TSyntax `wireLog → MacroM Term
  | `(wireLog| $e:ident ($xs,*)) => `(⟨$e, [$xs,*]⟩)
  | _ => Macro.throwUnsupported

private def change (s : Ident) (w : TSyntax `wireWrite) :
    MacroM (Ident × Term × Option (Ident × Term)) := do
  let debit (k : Ident) (i j x : Term) : MacroM (Ident × Term × Option (Ident × Term)) := do
    let tmp := mkIdentFrom k (← withFreshMacroScope <| MonadQuotation.addMacroScope `remaining)
    return (k, ← `(fun a b => if a = $i ∧ b = $j then $tmp else $s.$k a b),
      some (tmp, ← `(DSL.Checked.sub ($s.$k $i $j) $x)))
  let (name, key, op, value) ← match w with
    | `(wireWrite| $k:ident = $x) => return (k, x, none)
    | `(wireWrite| $k:ident += $x) => pure (k, none, ← `(DSL.Checked.add), x)
    | `(wireWrite| $k:ident -= $x) => pure (k, none, ← `(DSL.Checked.sub), x)
    | `(wireWrite| $k:ident [$i] += $x) => pure (k, some i, ← `(DSL.Checked.add), x)
    | `(wireWrite| $k:ident [$i] -= $x) => pure (k, some i, ← `(DSL.Checked.sub), x)
    | `(wireWrite| $k:ident [$i, $j] -= $x unless max) =>
      return ← debit k i j (← `(finiteDebit ($s.$k $i $j) $x))
    | `(wireWrite| $k:ident [$i, $j] -= $x) =>
      return ← debit k i j x
    | `(wireWrite| $k:ident [$i, $j] = $x) =>
      return (k, ← `(fun a b => if a = $i ∧ b = $j then $x else $s.$k a b), none)
    | `(wireWrite| $k:ident [$i] = $x) =>
      return (k, ← `(fun a => if a = $i then $x else $s.$k a), none)
    | _ => Macro.throwUnsupported
  let tmp := mkIdentFrom name (← withFreshMacroScope <| MonadQuotation.addMacroScope `result)
  if let some i := key then
    let updated ← `(fun a => if a = $i then $tmp else $s.$name a)
    return (name, updated, some (tmp, ← `($op ($s.$name $i) $value)))
  return (name, tmp, some (tmp, ← `($op ($s.$name) $value)))

-- Two deltas on the same book are a single movement. Matching the amount
-- syntactically avoids choosing one of two potentially different expressions.
private def movement (s : Ident) (debit credit : TSyntax `wireWrite) :
    MacroM (Option (Ident × Term)) := do
  match debit, credit with
  | `(wireWrite| $k:ident [$src] -= $n), `(wireWrite| $j:ident [$dst] += $m) =>
    if k.getId != j.getId then return none
    if n.raw != m.raw then
      Macro.throwErrorAt m "both balance changes must use the same amount"
    return some (k, ← `(transferUnits $s.$k $src $dst $n))
  | _, _ => return none

macro_rules
  | `(update $s:ident { $ws:wireWrite,* } $[emit $ls:wireLog]*) => do
    let logs ← ls.mapM eventTerm
    -- Pair opposite deltas on one field even when the same simultaneous
    -- update also assigns other fields. All reads refer to the entry state.
    let mut writes := ws.getElems
    let mut names := #[]
    let mut values := #[]
    let mut checks := #[]
    for a in ws.getElems do
      for b in ws.getElems do
        if let some (k,move) ← movement s a b then
          if names.any (fun i : Ident => i.getId == k.getId) then
            Macro.throwErrorAt k "duplicate movement in a simultaneous update"
          let tmp := mkIdentFrom k (← withFreshMacroScope <| MonadQuotation.addMacroScope `moved)
          names := names.push k
          values := values.push (← `($tmp:ident))
          checks := checks.push (tmp, move)
          writes := writes.filter (fun w => w.raw != a.raw && w.raw != b.raw)
    for w in writes do
      let (k,x,check) ← change s w
      if names.any (fun i : Ident => i.getId == k.getId) then
        Macro.throwErrorAt k "duplicate assignment in a simultaneous update"
      names := names.push k
      values := values.push x
      if let some pair := check then checks := checks.push pair
    let mut out ← `(pure {state := {$s with $[$names:ident := $values],*}, logs := [$logs,*]})
    for (tmp,op) in checks.reverse do
      let t : Ident := ⟨tmp.raw⟩
      out ← `(do
        let $t:ident ← $op:term
        $out:term)
    return out

end Hence.DSL.Fixed
