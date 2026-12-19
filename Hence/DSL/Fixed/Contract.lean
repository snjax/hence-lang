import Hence.DSL.Fixed.CheckedMath
import Hence.DSL.Fixed.Conserve

namespace Hence.DSL.Fixed.Concise
open Lean
open scoped Hence.DSL.Fixed

declare_syntax_cat wireParam
declare_syntax_cat wireEvent
declare_syntax_cat wireCtor
declare_syntax_cat wireState
declare_syntax_cat wireTransition
scoped syntax "internal" ident "(" ident,* ")" (":" ident)? "=>" term : wireTransition
scoped syntax ident noWs "(" term,* ")" : term
scoped syntax "indexed" wireTy : wireParam
scoped syntax wireTy : wireParam
scoped syntax "event" ident "(" wireParam,* ")" : wireEvent
scoped syntax "error" ident "(" wireTy,* ")" : wireEvent
scoped syntax:lead "require" "(" term ")" ("else" ident "(" term,* ")")? : term
scoped macro_rules
  | `(require ($cond:term)) => `(DSL.Fixed.require $cond)
scoped syntax "constructor" "(" (ident ":" wireTy),* ")" "=>" term : wireCtor
scoped syntax "state" ident,+ ":" ident : wireState
scoped syntax "state" ident,+ ":" ident "[" ident "]" : wireState
scoped syntax "state" ident,+ ":" ident "[" ident "," ident "]" : wireState
scoped syntax "contract" ident "(" ident "," ident ")" "{"
  wireState+ (&"reserve" num)?
  ("invariant" term)* wireEvent* ("let" ident ":=" term)* (wireCtor)? wireTransition* wireEntry* "}" : command

-- Resolve error names before Lean elaboration. A local binding must not
-- silently change which ABI declaration a guard refers to.
private def bindErrors (errors : Array (Ident × Ident × Nat)) (row : TSyntax cat) :
    MacroM (TSyntax cat) := do
  let out ← row.raw.replaceM fun stx => do
    let `(require ($cond:term) else $id:ident ($args:term,*)) := stx | return none
    let some (_,decl,n) := errors.find? (·.1.getId == id.getId)
      | Macro.throwErrorAt id "unknown ABI error"
    unless n == args.getElems.size do Macro.throwErrorAt id "wrong argument count for ABI error"
    return some (← `(requireOr $cond $decl:ident [$args,*])).raw
  return ⟨out⟩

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

private def isUInt (n : Name) : Bool := [`UInt, `Nat].contains n.eraseMacroScopes

/-- Preserve slot order across declarations. An address is a Nat whose
width the compiler must prove initially and after every successful action. -/
private def stateFields (s : Ident) (rows : Array (TSyntax `wireState)) :
    MacroM (Array Ident × Array Term × Array Term × Array Term × Nat × Bool) := do
  let mut fields : Array Ident := #[]
  let mut bounds := #[]
  let mut types := #[]
  let mut defaults := #[]
  let mut addressMask := 0
  let mut book := false
  for row in rows do
    let (names, ty, arity) ← match row with
      | `(wireState| state $ks:ident,* : $t:ident) => pure (ks, t, 0)
      | `(wireState| state $ks:ident,* : $t:ident [$key:ident]) => do
        unless isUInt t.getId && key.getId.eraseMacroScopes == `address do
          Macro.throwErrorAt row "expected UInt[address] for an indexed state field"
        pure (ks, t, 1)
      | `(wireState| state $ks:ident,* : $t:ident [$a:ident, $b:ident]) => do
        unless isUInt t.getId && a.getId.eraseMacroScopes == `address &&
            b.getId.eraseMacroScopes == `address do
          Macro.throwErrorAt row "expected UInt[address, address] for a pair table"
        pure (ks, t, 2)
      | _ => Macro.throwUnsupported
    book := book || arity == 1
    let kind := ty.getId.eraseMacroScopes
    unless isUInt kind || kind == `address do
      Macro.throwErrorAt ty "expected UInt or address for a state field"
    for k in names.getElems do
      if fields.any (fun f => f.getId == k.getId) then
        Macro.throwErrorAt k "duplicate state field"
      fields := fields.push k
      types := types.push (← match arity with
        | 2 => `(Nat → Nat → Nat) | 1 => `(Nat → Nat) | _ => `(Nat))
      defaults := defaults.push (← match arity with
        | 2 => `(fun _ _ => 0) | 1 => `(fun _ => 0) | _ => `(0))
      if kind == `address then
        addressMask := addressMask + 2 ^ (fields.size - 1)
        bounds := bounds.push (← `($s.$k < 2^160))
  return (fields, types, defaults, bounds, addressMask, book)

-- Elaborate the helper once, outside all endpoint argument scopes. The
-- compiler sees the original Flow syntax after beta reduction, including
-- calls under other binds.
elab "apply_transition% " call:term : term => do
  let fn ← Lean.Elab.Term.elabTerm call none
  let app := fn.consumeMData
  let some name := app.getAppFn.constName? | throwErrorAt call "expected a transition definition"
  let some (.defnInfo info) := (← getEnv).find? name
    | throwErrorAt call "expected a transition definition"
  unless info.levelParams.isEmpty do throwErrorAt call "expected a monomorphic transition"
  Core.betaReduce (mkAppN info.value app.getAppArgs)

private structure Transition where
  name : Ident
  decl : Ident
  params : Array Ident
  returnsNat : Bool
  body : Term

private def resolve (helpers : Array Transition) (b : Term) :
    MacroM (Option (Transition × Array Term)) := do
  let (fn, vals, tight) ← match b with
    | `($fn:ident($args:term,*)) => pure (fn, args.getElems, true)
    | `($fn:ident ($x:term, $args:term,*)) => pure (fn, #[x] ++ args.getElems, false)
    | `($fn:ident ()) => pure (fn, #[], false)
    | `($fn:ident ($x:term)) => pure (fn, #[x], false)
    | _ => return none
  let some h := helpers.find? (fun d => d.name.getId == fn.getId) | do
    if tight then Macro.throwErrorAt fn "unknown internal transition"
    return none
  unless vals.size == h.params.size do
    Macro.throwErrorAt b "wrong argument count for internal transition"
  return some (h, vals)

open Lean.Parser.Term in
private def sequence (steps : Array (TSyntax `doElem)) : MacroM Term := do
  let items ← steps.mapM (`(doSeqItem|$(·):doElem))
  `(do $items:doSeqItem*)

-- A helper returning a Nat takes the caller's remaining code as a continuation.
-- Inlining it leaves one chain of Flow effects for the IR to inspect. The
-- helper's own names are bound before any arguments from the caller are in scope.
private def expandBody (helpers : Array Transition) (s c : Ident) (ty b : Term)
    (isView : Bool) (k : Option Ident := none) : MacroM Term := do
  if helpers.isEmpty && k.isNone then return b
  -- Resolve implicit arguments in the entry scope, even in the presence
  -- of local bindings named like the state or the message.
  let st ← `(ident| entryState)
  let frame ← `(ident| entryFrame)
  let invoke (call : Term) (h : Transition) (vals : Array Term) (cont : Option Term) := do
    let id := h.decl
    if !h.returnsNat then
      if cont.isSome || isView then Macro.throwErrorAt call "expected an internal returning UInt"
      return ← `(apply_transition% ($id $st $frame $vals*))
    if cont.isNone && !isView then Macro.throwErrorAt call "expected an internal state transition"
    let next ← match cont with
      | some next => pure next
      | none => `(fun x => pure x)
    `(apply_transition% ($id $st $frame $vals* $ty $next))
  let terminal := k.map fun x => (x : Term)
  let scope (body : Term) := `(let $st := $s; let $frame := $c; $body)
  let `(do $seq:doSeq) := b | do
    if let some (h,vs) ← resolve helpers b then
      return ← scope (← invoke b h vs terminal)
    if k.isSome then Macro.throwErrorAt b "expected a do block ending in return or an internal call"
    return b
  let mut tail := #[]
  let mut used := false
  for step in (Parser.Term.getDoElems seq).reverse do
    if tail.isEmpty then
      if let `(doElem| $rhs:term) := step then
        if let some (h,vs) ← resolve helpers rhs then
          let call ← invoke rhs h vs terminal
          tail := #[← `(doElem| $call:term)]
          used := true
          continue
      if let some finish := k then
        let `(doElem| return $value:term) := step
          | Macro.throwErrorAt step "expected return of an internal UInt result"
        tail := #[← `(doElem| $finish:ident $value)]
        continue
    else if let `(doElem| let $x:ident ← $rhs:term) := step then
      if let some (h,vs) ← resolve helpers rhs then
        let cont ← `(fun $x:ident => $(← sequence tail.reverse))
        let call ← invoke rhs h vs (some cont)
        tail := #[← `(doElem| $call:term)]
        used := true
        continue
    else if k.isSome && (step matches `(doElem| return $_:term)) then
      Macro.throwErrorAt step "early return in internal UInt definition"
    tail := tail.push step
  if used then scope (← sequence tail.reverse)
  else if k.isSome then sequence tail.reverse
  else return b

-- An expression in the entry state and caller context. Its scope is outside
-- all ABI arguments, including arguments to internal transitions.
private def bindEntry (keys decls : Array Ident) (s c : Ident) (body : Term) : MacroM Term := do
  let mut result := body
  for k in keys.reverse, id in decls.reverse do
    result ← `(let $k := apply_transition% ($id $s $c); $result)
  return result

private def bindMethod (helpers : Array Transition) (keys decls : Array Ident) (s c : Ident)
    (row : TSyntax `wireEntry) :
    MacroM (TSyntax `wireEntry) := do
  let bind (b : Term) (isView : Bool) := do
    let ty ← if isView then `(Nat) else `(Result $(mkIdent `State))
    bindEntry keys decls s c (← expandBody helpers s c ty b isView)
  match row with
  | `(wireEntry| view $name:ident ($[$xs:ident : $ts:wireTy],*) : $ty:ident => $b) =>
    checkParams (#[s,c] ++ keys) xs
    `(wireEntry| view $name:ident ($[$xs:ident : $ts:wireTy],*) : $ty:ident =>
        $(← bind b true))
  | `(wireEntry| external $name:ident ($[$xs:ident : $ts:wireTy],*) => $b) =>
    checkParams (#[s,c] ++ keys) xs
    `(wireEntry| external $name:ident ($[$xs:ident : $ts:wireTy],*) =>
        $(← bind b false))
  | `(wireEntry| external $name:ident ($[$xs:ident : $ts:wireTy],*) : bool => $b) =>
    checkParams (#[s,c] ++ keys) xs
    `(wireEntry| external $name:ident ($[$xs:ident : $ts:wireTy],*) : bool =>
        $(← bind b false))
  | _ => Macro.throwUnsupported

/-- This is surface syntax for the same State, invariant, events, init
and methods that the Fixed compiler binds to its deployment theorem. -/
macro_rules
  | `(contract $ns:ident ($s:ident, $c:ident) {
        $rows:wireState* $[reserve $gap:num]?
        $[invariant $ps:term]* $es:wireEvent* $[let $keys:ident := $values:term]* $[$ctor:wireCtor]? $defs:wireTransition* $ms:wireEntry* }) => do
    checkParams #[] #[s,c]
    checkParams #[s,c] keys
    let decls ← keys.mapM fun name => do
      pure (mkIdentFrom name (← withFreshMacroScope <| MonadQuotation.addMacroScope name.getId))
    let mut errors := #[]
    let mut errorDefs := #[]
    for e in es do
      if let `(wireEvent| error $id:ident ($ts:wireTy,*)) := e then
        let tag := Syntax.mkStrLit id.getId.toString
        if errors.any (fun (x : Ident × Ident × Nat) => x.1.getId == id.getId) then
          Macro.throwErrorAt id "duplicate ABI error"
        let fields ← ts.getElems.mapM abiField
        let decl := mkIdentFrom id (← withFreshMacroScope <| MonadQuotation.addMacroScope id.getId)
        let mut words := 0
        for ty in ts.getElems do
          match ty with
          | `(wireTy| $_:ident [$len:num]) => words := words + len.getNat
          | _ => words := words + 1
        errors := errors.push (id,decl,words)
        errorDefs := errorDefs.push (← `(def $decl : ErrorDecl := ⟨$tag, [$fields,*]⟩)).raw
    let defs ← defs.mapM fun d => do bindErrors errors (← inferUpdates s ps d)
    let ms ← ms.mapM fun m => do bindErrors errors (← inferUpdates s ps m)
    let mut helpers : Array Transition := #[]
    for row in defs do
      let `(wireTransition| internal $name:ident ($args:ident,*) $[: $rt:ident]? => $b) := row
        | Macro.throwUnsupported
      checkParams (#[s,c] ++ keys) args.getElems
      checkParams (#[s,c] ++ keys) #[name]
      if let some t := rt then
        unless isUInt t.getId do
          Macro.throwErrorAt t "expected UInt for internal result"
      if helpers.any (fun d => d.name.getId == name.getId) then
        Macro.throwErrorAt name "duplicate internal transition"
      let id := mkIdentFrom name (← withFreshMacroScope <| MonadQuotation.addMacroScope name.getId)
      helpers := helpers.push ⟨name,id,args.getElems,rt.isSome,b⟩
    let ms ← ms.mapM (bindMethod helpers keys decls s c)
    let ty := mkIdent `State
    let (fields, types, defaults, bounds, addressMask, book) ← stateFields s rows
    let ps := bounds ++ ps
    let start ← `(namespace $ns)
    let decl ← `(structure $ty:ident where
      $[$fields:ident : $types:term := $defaults:term]*)
    let mut cmds := #[start.raw,decl.raw]
    if let some n := gap then
      unless book do
        Macro.throwErrorAt n "reserve requires a UInt[address] table"
      cmds := cmds.push (← `(def $(mkIdent `State.__fixedReserved) : Nat := $n:num)).raw
    -- Both scalar types elaborate to Nat. Retain the address positions for upgrades.
    if addressMask != 0 then
      let mask := Syntax.mkNumLit (toString addressMask)
      cmds := cmds.push (← `(def $(mkIdent `State.__fixedAddressMask) : Nat := $mask:num)).raw
    if let some first := ps[0]? then
      let mut pred := first
      for p in ps[1:] do pred ← `($pred ∧ $p)
      cmds := cmds.push (← `(invariant ($s) := $pred)).raw
    if !errors.isEmpty then
      let ids := errors.map (·.2.1)
      cmds := (cmds ++ errorDefs).push
        (← `(def $(mkIdent `errors) : List ErrorDecl := [$ids:ident,*])).raw
    let mut names := #[]
    for e in es do
      if e matches `(wireEvent| error $_:ident ($_:wireTy,*)) then continue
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
    for id in decls, value in values do
      cmds := cmds.push (← `(def $id ($s : $ty) ($c : Context) := fixed_execution% $value)).raw
    let mut prior := #[]
    for h in helpers do
      let id := h.decl
      let xs := h.params
      if h.returnsNat then
        let α ← `(ident| α)
        let k ← `(ident| k)
        let b ← expandBody prior s c α h.body true (some k)
        let body ← bindEntry keys decls s c b
        cmds := cmds.push (← `(def $id ($s : $ty) ($c : Context) $[($xs:ident : Nat)]*
            ($α : Type) ($k : Nat → Flow $α) : Flow $α := fixed_execution% $body)).raw
      else
        let b ← expandBody prior s c (← `(Result $ty)) h.body false
        let body ← bindEntry keys decls s c b
        cmds := cmds.push (← `(def $id ($s : $ty) ($c : Context) $[($xs:ident : Nat)]* :
            Flow (Result $ty) := fixed_execution% $body)).raw
      prior := prior.push h
    let apiDecl ← `(def $(mkIdent `methods) : List (Endpoint $ty) := api ($s, $c) { $ms:wireEntry* })
    let stop ← `(end $ns)
    return mkNullNode (cmds ++ #[events.raw,init.raw,apiDecl.raw,stop.raw])

end Hence.DSL.Fixed.Concise
