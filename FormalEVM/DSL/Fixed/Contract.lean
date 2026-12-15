import FormalEVM.DSL.Fixed.Syntax

namespace FormalEVM.DSL.Fixed.Concise
open Lean
open scoped FormalEVM.DSL.Fixed

declare_syntax_cat wireParam
declare_syntax_cat wireEvent
declare_syntax_cat wireCtor
scoped syntax "indexed" wireTy : wireParam
scoped syntax wireTy : wireParam
scoped syntax "event" ident "(" wireParam,* ")" : wireEvent
scoped syntax "constructor" "(" (ident ":" wireTy),* ")" "=>" term : wireCtor
scoped syntax "contract" ident "(" ident "," ident ")" "{"
  "state" ident,+ ":" &"Nat"
  ("invariant" term)* wireEvent* (wireCtor)? wireEntry* "}" : command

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

/-- This is surface syntax for the same State, invariant, events, init
and methods that the Fixed compiler binds to its deployment theorem. -/
macro_rules
  | `(contract $ns:ident ($s:ident, $c:ident) {
        state $fs:ident,* : Nat
        $[invariant $ps:term]* $es:wireEvent* $[$ctor:wireCtor]? $ms:wireEntry* }) => do
    checkParams #[] #[s,c]
    for method in ms do
      match method with
      | `(wireEntry| view $_:ident ($[$xs:ident : $_:wireTy],*) : $_:ident => $_) =>
        checkParams #[s,c] xs
      | `(wireEntry| external $_:ident ($[$xs:ident : $_:wireTy],*) => $_) =>
        checkParams #[s,c] xs
      | _ => Macro.throwUnsupported
    let ty := mkIdent `State
    let fields := fs.getElems
    let start ← `(namespace $ns)
    let decl ← `(structure $ty:ident where
      $[$fields:ident : Nat := 0]*)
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
    let apiDecl ← `(def $(mkIdent `methods) : List (Endpoint $ty) := api ($s, $c) { $ms:wireEntry* })
    let stop ← `(end $ns)
    return mkNullNode (cmds ++ #[events.raw,init.raw,apiDecl.raw,stop.raw])

end FormalEVM.DSL.Fixed.Concise

