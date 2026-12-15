import FormalEVM.DSL.Fixed.CheckedMath
import FormalEVM.DSL.Fixed.Syntax

namespace FormalEVM.DSL.Fixed.Concise
open Lean
open scoped FormalEVM.DSL.Fixed

declare_syntax_cat wireParam
declare_syntax_cat wireEvent
declare_syntax_cat wireCtor
declare_syntax_cat wireState
declare_syntax_cat wireTransition
scoped syntax "internal" ident "(" ident,* ")" "=>" term : wireTransition
scoped syntax "indexed" wireTy : wireParam
scoped syntax wireTy : wireParam
scoped syntax "event" ident "(" wireParam,* ")" : wireEvent
scoped syntax "constructor" "(" (ident ":" wireTy),* ")" "=>" term : wireCtor
scoped syntax "state" ident,+ ":" ident : wireState
scoped syntax "state" ident,+ ":" ident "[" ident "]" : wireState
scoped syntax "state" ident,+ ":" ident "[" ident "," ident "]" : wireState
scoped syntax "contract" ident "(" ident "," ident ")" "{"
  wireState+
  ("invariant" term)* wireEvent* (wireCtor)? wireTransition* wireEntry* "}" : command

private def parameter : TSyntax `wireParam → MacroM Term
  | `(wireParam| indexed $t:wireTy) => do `(($(← abiField t), true))
  | `(wireParam| $t:wireTy) => do `(($(← abiField t), false))
  | _ => Macro.throwUnsupported

private def checkParams (context : Array Ident) (args : Array Ident) : MacroM Unit := do
  let mut seen := context
  for arg in args do
    if seen.any (fun k => k.getId == arg.getId) then
      Macro.throwErrorAt arg "duplicate parameter or shadowed contract binding"
    seen := seen.push arg

/-- Preserve slot order across declarations. An address is a Nat whose
width the compiler must prove initially and after every successful action. -/
private def stateFields (s : Ident) (rows : Array (TSyntax `wireState)) :
    MacroM (Array Ident × Array Term × Array Term × Array Term) := do
  let mut fields : Array Ident := #[]
  let mut bounds := #[]
  let mut types := #[]
  let mut defaults := #[]
  for row in rows do
    let (names, ty, arity) ← match row with
      | `(wireState| state $ks:ident,* : $t:ident) => pure (ks, t, 0)
      | `(wireState| state $ks:ident,* : $t:ident [$key:ident]) => do
        unless t.getId.eraseMacroScopes == `Nat && key.getId.eraseMacroScopes == `address do
          Macro.throwErrorAt row "expected Nat[address] for an indexed state field"
        pure (ks, t, 1)
      | `(wireState| state $ks:ident,* : $t:ident [$a:ident, $b:ident]) => do
        unless t.getId.eraseMacroScopes == `Nat && a.getId.eraseMacroScopes == `address &&
            b.getId.eraseMacroScopes == `address do
          Macro.throwErrorAt row "expected Nat[address, address] for a pair table"
        pure (ks, t, 2)
      | _ => Macro.throwUnsupported
    let kind := ty.getId.eraseMacroScopes
    unless kind == `Nat || kind == `address do
      Macro.throwErrorAt ty "expected Nat or address for a state field"
    for k in names.getElems do
      if fields.any (fun f => f.getId == k.getId) then
        Macro.throwErrorAt k "duplicate state field"
      fields := fields.push k
      types := types.push (← match arity with
        | 2 => `(Nat → Nat → Nat) | 1 => `(Nat → Nat) | _ => `(Nat))
      defaults := defaults.push (← match arity with
        | 2 => `(fun _ _ => 0) | 1 => `(fun _ => 0) | _ => `(0))
      if kind == `address then
        bounds := bounds.push (← `($s.$k < 2^160))
  return (fields, types, defaults, bounds)

-- Elaborate the helper once, outside all endpoint argument scopes. The
-- compiler then sees the original Flow syntax after just one beta reduction.
elab "apply_transition% " call:term : term => do
  let fn ← Lean.Elab.Term.elabTerm call none
  let app := fn.consumeMData
  let some name := app.getAppFn.constName? | throwErrorAt call "expected a transition definition"
  let some (.defnInfo info) := (← getEnv).find? name
    | throwErrorAt call "expected a transition definition"
  unless info.levelParams.isEmpty do throwErrorAt call "expected a monomorphic transition"
  return (mkAppN info.value app.getAppArgs).headBeta

private structure Transition where
  name : Ident
  decl : Ident
  params : Array Ident
  body : Term

private def expandTransition (helpers : Array Transition) (s c : Ident) (method : TSyntax `wireEntry) :
    MacroM (TSyntax `wireEntry) := do
  let `(wireEntry| external $name:ident ($[$xs:ident : $ts:wireTy],*) => $b) := method
    | return method
  let (fn, vals) ← match b with
    | `($fn:ident ($x:term, $args:term,*)) => pure (fn, #[x] ++ args.getElems)
    | `($fn:ident ()) => pure (fn, #[])
    | `($fn:ident ($x:term)) => pure (fn, #[x])
    | _ => return method
  let some h := helpers.find? (fun d => d.name.getId == fn.getId) | return method
  unless vals.size == h.params.size do
    Macro.throwErrorAt b "wrong argument count for internal transition"
  let id := h.decl
  `(wireEntry| external $name:ident ($[$xs:ident : $ts:wireTy],*) =>
      apply_transition% ($id $s $c $vals*))

/-- This is surface syntax for the same State, invariant, events, init
and methods that the Fixed compiler binds to its deployment theorem. -/
macro_rules
  | `(contract $ns:ident ($s:ident, $c:ident) {
        $rows:wireState*
        $[invariant $ps:term]* $es:wireEvent* $[$ctor:wireCtor]? $defs:wireTransition* $ms:wireEntry* }) => do
    checkParams #[] #[s,c]
    let mut helpers : Array Transition := #[]
    for row in defs do
      let `(wireTransition| internal $name:ident ($args:ident,*) => $b) := row
        | Macro.throwUnsupported
      checkParams #[s,c] args.getElems
      if helpers.any (fun d => d.name.getId == name.getId) then
        Macro.throwErrorAt name "duplicate internal transition"
      let id := mkIdentFrom name (← withFreshMacroScope <| MonadQuotation.addMacroScope name.getId)
      helpers := helpers.push ⟨name,id,args.getElems,b⟩
    let ms ← ms.mapM (expandTransition helpers s c)
    for method in ms do
      match method with
      | `(wireEntry| view $_:ident ($[$xs:ident : $_:wireTy],*) : $_:ident => $_) =>
        checkParams #[s,c] xs
      | `(wireEntry| external $_:ident ($[$xs:ident : $_:wireTy],*) => $_) =>
        checkParams #[s,c] xs
      | `(wireEntry| external $_:ident ($[$xs:ident : $_:wireTy],*) : bool => $_) =>
        checkParams #[s,c] xs
      | _ => Macro.throwUnsupported
    let ty := mkIdent `State
    let (fields, types, defaults, bounds) ← stateFields s rows
    let ps := bounds ++ ps
    let start ← `(namespace $ns)
    let decl ← `(structure $ty:ident where
      $[$fields:ident : $types:term := $defaults:term]*)
    let mut cmds := #[start.raw,decl.raw]
    if let some first := ps[0]? then
      let mut pred := first
      for p in ps[1:] do pred ← `($pred ∧ $p)
      cmds := cmds.push (← `(invariant ($s) := $pred)).raw
    let mut names := #[]
    for e in es do
      let `(wireEvent| event $id:ident ($args:wireParam,*)) := e | Macro.throwUnsupported
      let tag := Syntax.mkStrLit id.getId.toString
      let inputs ← args.getElems.mapM parameter
      cmds := cmds.push (← `(def $id : Event := ⟨$tag, [$inputs,*]⟩)).raw
      names := names.push id
    let events ← `(def $(mkIdent `events) : List Event := [$names:ident,*])
    let boot ← match ctor with
      | some ctor => do
        let `(wireCtor| constructor ($[$xs:ident : $ts:wireTy],*) => $b) := ctor | Macro.throwUnsupported
        checkParams #[s,c] xs
        `(creation ($c) ($[$xs:ident : $ts:wireTy],*) => $b)
      | none => `(creation ($c) () => pure {})
    let init ← `(def $(mkIdent `init) : Constructor $ty := $boot)
    for h in helpers do
      let id := h.decl
      let xs := h.params
      let body := h.body
      cmds := cmds.push (← `(def $id ($s : $ty) ($c : Context) $[($xs:ident : Nat)]* :
          Flow (Result $ty) := $body)).raw
    let apiDecl ← `(def $(mkIdent `methods) : List (Endpoint $ty) := api ($s, $c) { $ms:wireEntry* })
    let stop ← `(end $ns)
    return mkNullNode (cmds ++ #[events.raw,init.raw,apiDecl.raw,stop.raw])

end FormalEVM.DSL.Fixed.Concise

