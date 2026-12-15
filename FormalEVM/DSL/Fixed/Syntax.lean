import FormalEVM.DSL.Fixed.Protocol
import Lean

namespace FormalEVM.DSL.Fixed
open Lean

declare_syntax_cat wireTy
declare_syntax_cat wireEntry
scoped syntax ident : wireTy
scoped syntax ident "[" num "]" : wireTy
scoped syntax "view" ident "(" (ident ":" wireTy),* ")" ":" ident "=>" term : wireEntry
scoped syntax "external" ident "(" (ident ":" wireTy),* ")" "=>" term : wireEntry
scoped syntax "api" "(" ident "," ident ")" "{" wireEntry* "}" : term
scoped syntax "creation" "(" ident ")" "(" (ident ":" wireTy),* ")" "=>" term : term

/-- An optional state condition. Like the rest of this syntax it only
elaborates to a definition. The compiler proves its preservation. -/
scoped syntax "invariant" "(" ident ")" ":=" term : command

macro_rules
  | `(invariant ($s:ident) := $body:term) => do
    let name := mkIdent `invariant
    let state := mkIdent `State
    `(def $name ($s : $state) : Prop := $body)

private def atom (t : Ident) : MacroM Term :=
  match t.getId.toString with
  | "address" => `(Atom.address)
  | "uint256" => `(Atom.uint)
  | "int128" => `(Atom.int128)
  | "bool" => `(Atom.bool)
  | _ => Macro.throwErrorAt t "expected address, uint256, bool or int128"

private def field : TSyntax `wireTy → MacroM Term
  | `(wireTy| $t:ident) => do `(Field.scalar $(← atom t))
  | `(wireTy| $t:ident [$n:num]) => do
    if n.getNat = 0 then Macro.throwErrorAt n "empty fixed array"
    `(Field.vector $(← atom t) $n)
  | _ => Macro.throwUnsupported

private def entry (s c : Ident) : TSyntax `wireEntry → MacroM Term
  | `(wireEntry| view $name:ident ($[$xs:ident : $ts:wireTy],*) : $ty:ident => $b) => do
    let name := Syntax.mkStrLit name.getId.toString
    let fields ← ts.mapM field
    `(query $name [$fields,*] $(← atom ty) fun $s $c $xs* => (show Flow _ from $b))
  | `(wireEntry| external $name:ident ($[$xs:ident : $ts:wireTy],*) => $b) => do
    let name := Syntax.mkStrLit name.getId.toString
    let fields ← ts.mapM field
    `(action $name [$fields,*] fun $s $c $xs* => (show Flow _ from $b))
  | _ => Macro.throwUnsupported

macro_rules
  | `(api ($s:ident, $c:ident) { $es:wireEntry* }) => do
    let entries ← es.mapM (entry s c)
    `([$entries,*])
  | `(creation ($c:ident) ($[$xs:ident : $ts:wireTy],*) => $b) => do
    let fields ← ts.mapM field
    `(boot [$fields,*] fun $c $xs* => (show Flow _ from $b))

end FormalEVM.DSL.Fixed
